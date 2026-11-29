module

public import Minimality.Type24OB1EE6

/-!
# Type 24 on `OB1`: `OB1VE4Fac` from `OB1VE4Rim` (nopert229 notes/OB1-ASSEMBLY.md, OB1VE6; Carbon A110 refereed)

`OB1VE4Fac` asks for `h₀ ≤ h₄` on the V side of a V/E pair.  If `h₄ < h₀`, then `φ₄(v₃) > 0` (`phi4_v3_pos_iff`), so
clause 1 of `FaceV3Crown` says the 4-rim `(z₀, z₆, z₃, z₅)` at `v₃` is not strict crown-free.  Here (Carbon A110 Sec. 1,
2, refereed exactly):

- the ray identities `ve6_ray_V4`, `ve6_ray_WV`: `V₄ = h₀ T - (h₀ - h₄)(x₃ - x₀)` and
  `W_V = (h₀ - h₅)(x₃ - x₀) - h₀ (x₅ - x₀)` are positive multiples of `a2t7V3` (all three lie on
  `ker N₃ ∩ ker N₇`; the scalars are read off at facets `8 = 346` and `6 = 235`);
- `ve6_z36_v3`: `h₄ < h₀`, `z₃ ≤ z₆` at `T` (`OB1VE4Rim`) and the twin letter `⟪x₀ - x₂, x₃ - x₆⟫ ≤ 0` (the twin's
  `z'₀ ≤ z'₆` at its `E₀' = x₃ - x₆`) give `z₃ < z₆` at `v₃` (kills crown A and the tie `z₃ = z₆`).  This is A110
  Thm 2.1 with its two letters `WL`, `E1` replaced by their sum: `⟪x₀ - x₂, E₀'⟫ = a₃ WL + (1 - c₃) E1`; the `E1` letter
  FAILS on 6 sampled V/E sides, the sum holds strictly on all 6986 (notes OB1VE6);
- `ve6_not_crownB_v3`: `h₅ ≤ h₀` kills `z₃ ≤ z₅ ∧ z₀ ≤ z₅` at `v₃` (A110 Thm 1.2, `⟪W_V, W_V⟫` identity);
- `ve6_fac_of_rim`: the V-side letters, `OB1VE4Rim`, the twin letter and the tail `VE6TailLet` (`h₄ < h₀ → h₅ ≤ h₀`
  and no tie `z₀ = z₆`, `z₃ = z₅`, `z₅ = z₀` at `v₃`) give `h₀ ≤ h₄`;
- the open Props `OB1VE6L` (twin letter) and `OB1VE6Tail`, `ve6_fac_of_parts : OB1VE4Rim → OB1VE6L → OB1VE6Tail →
  OB1VE4Fac`, and `ve6_frontier_openOB1` (`ee6_frontier_openOB1` with `OB1VE6L`, `OB1VE6Tail` in place of
  `OB1VE4Fac`);
- the strict letter `⟪x₀ - x₂, x₃ - x₆⟫ < 0` also kills `VE5Chain` of the twin (`ve6_not_chain_of_L`, chain conjunct
  `z'₆ ≤ z'₀`): `OB1VE6Ls → OB1VE6L` and `OB1VE6Ls → OB1VE5RimB2`, and `ve6_frontier2_openOB1` (`OB1VE6Ls`,
  `OB1VE6Tail` in place of `OB1VE4Fac`, `OB1VE5RimB2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## Linear algebra -/

open Matrix in
/-- If the matrix `⟪wᵢ, uⱼ⟫` is nonsingular, a vector orthogonal to `u₁, u₂, u₃` vanishes (copy of the private
`Type24QuadNormal.eq_zero_of_inner_basis`). -/
theorem ve6_eq_zero_of_inner_basis {u₁ u₂ u₃ N₁ N₂ N₃ D : ℝ³}
    (hdet : (Matrix.of ![![⟪N₁, u₁⟫, ⟪N₁, u₂⟫, ⟪N₁, u₃⟫],
        ![⟪N₂, u₁⟫, ⟪N₂, u₂⟫, ⟪N₂, u₃⟫],
        ![⟪N₃, u₁⟫, ⟪N₃, u₂⟫, ⟪N₃, u₃⟫]]).det ≠ 0)
    (h1 : ⟪D, u₁⟫ = 0) (h2 : ⟪D, u₂⟫ = 0) (h3 : ⟪D, u₃⟫ = 0) : D = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![N₁, N₂, N₃]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.transpose (Matrix.of ![u₁, u₂, u₃])
  have hAB : A * B = Matrix.of ![![⟪N₁, u₁⟫, ⟪N₁, u₂⟫, ⟪N₁, u₃⟫],
      ![⟪N₂, u₁⟫, ⟪N₂, u₂⟫, ⟪N₂, u₃⟫],
      ![⟪N₃, u₁⟫, ⟪N₃, u₂⟫, ⟪N₃, u₃⟫]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three, PiLp.inner_apply, mul_comm]
  have hBdet : B.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hAB, Matrix.det_mul, h0, mul_zero]
  have hD : (fun i => D i) ᵥ* B = 0 := by
    ext j
    fin_cases j
    · simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three, PiLp.inner_apply, mul_comm] using h1
    · simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three, PiLp.inner_apply, mul_comm] using h2
    · simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three, PiLp.inner_apply, mul_comm] using h3
  have hD0 := Matrix.eq_zero_of_vecMul_eq_zero hBdet hD
  ext i
  exact congrFun hD0 i

/-- A facet functional is affine: `⟪x_v, N_t⟫ = f_t(x_v) + c_t`. -/
theorem ve6_affine (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ∃ c : ℝ, ∀ v, ⟪x v, F.N t⟫ = F.f t (x v) + c :=
  ⟨⟪x 0, F.N t⟫ - F.f t (x 0), fun v => by
    have := F.hN t (x v) (x 0); rw [real_inner_comm, inner_sub_left] at this; linarith⟩

/-- `⟪x_v - x_w, N_t⟫ = f_t(x_v) - f_t(x_w)`. -/
theorem ve6_inner_N (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v w : Fin 7) :
    ⟪x v - x w, F.N t⟫ = F.f t (x v) - F.f t (x w) := by
  rw [real_inner_comm, F.hN]

/-! ## The ray identities (A110 Thm 1.1) -/

/-- **`V₄` is a positive multiple of `a2t7V3`** (A110 Thm 1.1): `f₃(x₆) f₈(x₂) V₄ = -h₄ f₈(x₀) a2t7V3` with
`V₄ = h₀ T - (h₀ - h₄)(x₃ - x₀)` (both on `ker N₃ ∩ ker N₇`; `N₃, N₇, N₈` independent at `x₃`). -/
theorem ve6_ray_V4 (F : S0xFac 9 s0x_S24 x) :
    (F.f 3 (x 6) * F.f 8 (x 2)) • (h236 x 0 • (x 4 - x 0) - (h236 x 0 - h236 x 4) • (x 3 - x 0)) =
      (-(h236 x 4 * F.f 8 (x 0))) • a2t7V3 F := by
  rw [← sub_eq_zero]
  obtain ⟨c3, hc3⟩ := ve6_affine F 3
  obtain ⟨c7, hc7⟩ := ve6_affine F 7
  obtain ⟨c8, hc8⟩ := ve6_affine F 8
  have z30 := F.zero 3 0 (by decide); have z33 := F.zero 3 3 (by decide); have z34 := F.zero 3 4 (by decide)
  have z72 := F.zero 7 2 (by decide); have z73 := F.zero 7 3 (by decide); have z76 := F.zero 7 6 (by decide)
  have z83 := F.zero 8 3 (by decide); have z84 := F.zero 8 4 (by decide); have z86 := F.zero 8 6 (by decide)
  have f70 := fac7_eq_h236 F 0; have f74 := fac7_eq_h236 F 4
  apply ve6_eq_zero_of_inner_basis (u₁ := F.N 3) (u₂ := F.N 7) (u₃ := F.N 8) (N₁ := x 0 - x 3)
    (N₂ := x 2 - x 3) (N₃ := x 6 - x 3)
  · intro h0
    rw [Matrix.det_fin_three] at h0
    simp [ve6_inner_N, z30, z33, z72, z73, z76, z83, z86,
      (F.neg 7 0 (by decide)).ne, (F.neg 8 2 (by decide)).ne, (F.neg 3 6 (by decide)).ne] at h0
  all_goals simp only [a2t7V3, inner_sub_left, inner_add_left, real_inner_smul_left]
  · simp only [hc3, z30, z33, z34]; ring
  · simp only [hc7, z72, z73, z76]
    rw [f70, f74]; ring
  · simp only [hc8, z83, z84, z86]; ring

/-- **`W_V` is a positive multiple of `a2t7V3`** (A110 Thm 1.1): `-f₃(x₂) f₆(x₆) W_V = h₅ f₆(x₀) a2t7V3` with
`W_V = (h₀ - h₅)(x₃ - x₀) - h₀ (x₅ - x₀)` (`N₃, N₇, N₆` independent at `x₃`). -/
theorem ve6_ray_WV (F : S0xFac 9 s0x_S24 x) :
    (-(F.f 3 (x 2) * F.f 6 (x 6))) • ((h236 x 0 - h236 x 5) • (x 3 - x 0) - h236 x 0 • (x 5 - x 0)) =
      (h236 x 5 * F.f 6 (x 0)) • a2t7V3 F := by
  rw [← sub_eq_zero]
  obtain ⟨c3, hc3⟩ := ve6_affine F 3
  obtain ⟨c7, hc7⟩ := ve6_affine F 7
  obtain ⟨c6, hc6⟩ := ve6_affine F 6
  have z30 := F.zero 3 0 (by decide); have z33 := F.zero 3 3 (by decide); have z35 := F.zero 3 5 (by decide)
  have z72 := F.zero 7 2 (by decide); have z73 := F.zero 7 3 (by decide); have z76 := F.zero 7 6 (by decide)
  have z62 := F.zero 6 2 (by decide); have z63 := F.zero 6 3 (by decide); have z65 := F.zero 6 5 (by decide)
  have f70 := fac7_eq_h236 F 0; have f75 := fac7_eq_h236 F 5
  apply ve6_eq_zero_of_inner_basis (u₁ := F.N 3) (u₂ := F.N 7) (u₃ := F.N 6) (N₁ := x 2 - x 3)
    (N₂ := x 0 - x 3) (N₃ := x 5 - x 3)
  · intro h0
    rw [Matrix.det_fin_three] at h0
    simp [ve6_inner_N, z30, z33, z35, z72, z73, z62, z63, z65,
      (F.neg 3 2 (by decide)).ne, (F.neg 6 0 (by decide)).ne, (F.neg 7 5 (by decide)).ne] at h0
  all_goals simp only [a2t7V3, inner_sub_left, inner_add_left, real_inner_smul_left]
  · simp only [hc3, z30, z33, z35]; ring
  · simp only [hc7, z72, z73, z76]
    rw [f70, f75]; ring
  · simp only [hc6, z62, z63, z65]; ring

/-- `a2t7V3 = (-f₃(x₆)) a2v3` read through any form: `(-f₃(x₆)) ⟪n, a2v3⟫ = ⟪n, a2t7V3⟫`. -/
theorem ve6_a2v3_scale (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (n : ℝ³) :
    (-F.f 3 (x 6)) * ⟪n, a2v3 x F⟫ = ⟪n, a2t7V3 F⟫ := by
  have hm := faceV3_v3_mul F h3 n
  have e0 : ⟪F.N 3, x 3 - x 2⟫ = -F.f 3 (x 2) := by
    rw [← F.hN 3 (x 3) (x 2), F.zero 3 3 (by decide)]; ring
  have e1 : ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) - F.f 3 (x 2) := (F.hN 3 (x 6) (x 2)).symm
  rw [e0, e1] at hm
  rw [a2t7V3_eq_segment F, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination hm

/-! ## The rim at `v₃` when `h₄ < h₀` (A110 Thm 2.1, 1.2) -/

/-- **`z₃ < z₆` at `v₃`** (A110 Thm 2.1, letters combined): on `b₃ > 1`, `φ₃(u) ≤ 0`, `h₄ < h₀`, `z₃ ≤ z₆` at `T` and
`⟪x₀ - x₂, x₃ - x₆⟫ ≤ 0`.  From `z₃ ≥ z₆` at `v₃`: `⟪x₃ - x₆, V₄⟫ ≥ 0` (`ve6_ray_V4`), so `⟪x₃ - x₆, x₃ - x₀⟫ ≤ 0`,
so `⟪x₃ - x₆, x₃ - x₂⟫ ≤ 0`; but `⟪x₃ - x₆, a2t7V3⟫ = -f₃(x₆) ⟪x₃ - x₆, x₃ - x₂⟫ + f₃(x₂) |x₃ - x₆|² < 0`. -/
theorem ve6_z36_v3 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0)
    (hh : h236 x 4 < h236 x 0) (hR : ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫) (hL : ⟪x 0 - x 2, x 3 - x 6⟫ ≤ 0) :
    ⟪x 3, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫ := by
  have h3 := faceV3_N3_E1 F hb3 hN3
  have f36 := F.neg 3 6 (by decide); have f32 := F.neg 3 2 (by decide)
  have f80 := F.neg 8 0 (by decide); have f82 := F.neg 8 2 (by decide)
  have hh4 : 0 < h236 x 4 := h236_pos_of_fac F (by decide)
  have hh0 : 0 < h236 x 0 := h236_pos_of_fac F (by decide)
  by_contra hc; push Not at hc
  have hs : 0 ≤ ⟪x 3 - x 6, a2t7V3 F⟫ := by
    rw [← ve6_a2v3_scale F h3, inner_sub_left]
    exact mul_nonneg (by linarith) (by linarith)
  have hr := congrArg (fun w => ⟪x 3 - x 6, w⟫) (ve6_ray_V4 F)
  simp only [real_inner_smul_right] at hr
  rw [inner_sub_right] at hr
  simp only [real_inner_smul_right] at hr
  have hT : ⟪x 3 - x 6, x 4 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have hk : 0 < F.f 3 (x 6) * F.f 8 (x 2) := mul_pos_of_neg_of_neg f36 f82
  have hm : 0 ≤ -(h236 x 4 * F.f 8 (x 0)) * ⟪x 3 - x 6, a2t7V3 F⟫ :=
    mul_nonneg (by nlinarith) hs
  have hV4 : 0 ≤ h236 x 0 * ⟪x 3 - x 6, x 4 - x 0⟫ - (h236 x 0 - h236 x 4) * ⟪x 3 - x 6, x 3 - x 0⟫ := by
    by_contra hn; push Not at hn; nlinarith
  have h30 : ⟪x 3 - x 6, x 3 - x 0⟫ ≤ 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos (sub_pos.2 hh) hn, mul_nonpos_of_nonneg_of_nonpos hh0.le hT]
  have hE : ⟪x 3 - x 6, x 3 - x 2⟫ ≤ 0 := by
    have e : x 3 - x 2 = (x 3 - x 0) + (x 0 - x 2) := by abel
    rw [e, inner_add_right, real_inner_comm (x 0 - x 2)]; linarith
  have hne : x 3 - x 6 ≠ 0 := by
    intro h0
    have := F.hN 3 (x 3) (x 6)
    rw [h0, inner_zero_right, F.zero 3 3 (by decide)] at this
    linarith
  have hsq : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 hne
  have hv : ⟪x 3 - x 6, a2t7V3 F⟫ =
      (-F.f 3 (x 6)) * ⟪x 3 - x 6, x 3 - x 2⟫ + F.f 3 (x 2) * ⟪x 3 - x 6, x 3 - x 6⟫ := by
    rw [a2t7V3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 f36).le hE, mul_neg_of_neg_of_pos f32 hsq]

/-- **Crown B at `v₃` is impossible when `h₅ ≤ h₀`** (A110 Thm 1.2): `W_V = (h₀ - h₅)(x₃ - x₅) + h₅ (x₀ - x₅)` is a
positive multiple of `v₃`, so `z₃ ≤ z₅` and `z₀ ≤ z₅` at `v₃` give `|W_V|² ≤ 0`. -/
theorem ve6_not_crownB_v3 (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (h50 : h236 x 5 ≤ h236 x 0) :
    ¬ (⟪x 3, a2v3 x F⟫ ≤ ⟪x 5, a2v3 x F⟫ ∧ ⟪x 0, a2v3 x F⟫ ≤ ⟪x 5, a2v3 x F⟫) := by
  rintro ⟨h35, h05⟩
  have f36 := F.neg 3 6 (by decide); have f32 := F.neg 3 2 (by decide)
  have f60 := F.neg 6 0 (by decide); have f66 := F.neg 6 6 (by decide)
  have hh5 : 0 < h236 x 5 := h236_pos_of_fac F (by decide)
  set W := (h236 x 0 - h236 x 5) • (x 3 - x 0) - h236 x 0 • (x 5 - x 0) with hW
  have hray := ve6_ray_WV F
  rw [← hW] at hray
  have hk : -(F.f 3 (x 2) * F.f 6 (x 6)) < 0 := by nlinarith [mul_pos_of_neg_of_neg f32 f66]
  have hm : h236 x 5 * F.f 6 (x 0) < 0 := mul_neg_of_pos_of_neg hh5 f60
  -- `⟪n, W⟫ ≤ 0` whenever `⟪n, v₃⟫ ≤ 0`
  have key : ∀ n : ℝ³, ⟪n, a2v3 x F⟫ ≤ 0 → ⟪n, W⟫ ≤ 0 := by
    intro n hn
    have e := congrArg (fun w => ⟪n, w⟫) hray
    simp only [real_inner_smul_right] at e
    rw [← ve6_a2v3_scale F h3] at e
    have : 0 ≤ h236 x 5 * F.f 6 (x 0) * (-F.f 3 (x 6) * ⟪n, a2v3 x F⟫) :=
      mul_nonneg_of_nonpos_of_nonpos hm.le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn)
    by_contra hc; push Not at hc; nlinarith
  have k35 := key (x 3 - x 5) (by rw [inner_sub_left]; linarith)
  have k05 := key (x 0 - x 5) (by rw [inner_sub_left]; linarith)
  have hWe : W = (h236 x 0 - h236 x 5) • (x 3 - x 5) + h236 x 5 • (x 0 - x 5) := by rw [hW]; module
  have hsq : ⟪W, W⟫ = (h236 x 0 - h236 x 5) * ⟪x 3 - x 5, W⟫ + h236 x 5 * ⟪x 0 - x 5, W⟫ := by
    nth_rewrite 1 [hWe]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hne : W ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hray
    have := congrArg (fun w => ⟪F.N 8, w⟫) hray
    simp only [inner_zero_right, real_inner_smul_right] at this
    have h8 : ⟪F.N 8, a2t7V3 F⟫ = F.f 3 (x 6) * F.f 8 (x 2) := by
      rw [a2t7V3, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 8 (x 3) (x 2),
        ← F.hN 8 (x 3) (x 6), F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
      ring
    rw [h8] at this
    have := mul_pos_of_neg_of_neg f36 (F.neg 8 2 (by decide))
    have : h236 x 5 * F.f 6 (x 0) * (F.f 3 (x 6) * F.f 8 (x 2)) < 0 := mul_neg_of_neg_of_pos hm this
    linarith
  have hpos : 0 < ⟪W, W⟫ := real_inner_self_pos.2 hne
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h50) k35, mul_nonpos_of_nonneg_of_nonpos hh5.le k05]

/-- Order lemma: `z₃ < z₆`, not (`z₃ ≤ z₅` and `z₀ ≤ z₅`), and no tie `z₀ = z₆`, `z₃ = z₅`, `z₅ = z₀` make the
4-rim `(z₀, z₆, z₃, z₅)` strict crown-free. -/
theorem ve6_cpDepthOK {z0 z6 z3 z5 : ℝ} (h36 : z3 < z6) (hB : ¬ (z3 ≤ z5 ∧ z0 ≤ z5)) (t06 : z0 ≠ z6)
    (t35 : z3 ≠ z5) (t50 : z5 ≠ z0) : CpDepthOK z0 z6 z3 z5 := by
  refine ⟨t06.symm, h36.ne, t35.symm, t50.symm, fun h => hB ⟨h.2.2.1.le, h.2.2.2.le⟩, fun h => ?_⟩
  linarith [h.2.1]

/-! ## `h₀ ≤ h₄` -/

/-- The tail letters of `ve6_fac_of_rim` (needed only when `h₄ < h₀`): `h₅ ≤ h₀` and no tie `z₀ = z₆`, `z₃ = z₅`,
`z₅ = z₀` at `v₃`. -/
def VE6TailLet (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  h236 x 4 < h236 x 0 → h236 x 5 ≤ h236 x 0 ∧ ⟪x 0, a2v3 x F⟫ ≠ ⟪x 6, a2v3 x F⟫ ∧
    ⟪x 3, a2v3 x F⟫ ≠ ⟪x 5, a2v3 x F⟫ ∧ ⟪x 5, a2v3 x F⟫ ≠ ⟪x 0, a2v3 x F⟫

/-- **`h₀ ≤ h₄` on a V side** from `z₃ ≤ z₆` at `T` (`OB1VE4Rim`), the twin letter `⟪x₀ - x₂, x₃ - x₆⟫ ≤ 0` and the
tail: if `h₄ < h₀`, `φ₄(v₃) > 0` and the rim at `v₃` is strict crown-free, against `FaceV3Crown` clause 1. -/
theorem ve6_fac_of_rim (F : S0xFac 9 s0x_S24 x) (hV : OB1VRes x F) (hR : ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫)
    (hL : ⟪x 0 - x 2, x 3 - x 6⟫ ≤ 0) (hT : VE6TailLet x F) : h236 x 0 ≤ h236 x 4 := by
  obtain ⟨hb3, hN3, hC⟩ := hV
  by_contra hh; push Not at hh
  have h3 := faceV3_N3_E1 F hb3 hN3
  obtain ⟨h50, t06, t35, t50⟩ := hT hh
  have h4 : 0 < ⟪F.N 4, a2v3 x F⟫ := by
    have hp : 0 < ⟪F.N 4, a2t7V3 F⟫ := by
      rw [phi4_v3_pos_iff F, fac7_eq_h236 F 0, fac7_eq_h236 F 4]
      nlinarith [F.neg 7 1 (by decide)]
    rw [← ve6_a2v3_scale F h3] at hp
    have := F.neg 3 6 (by decide)
    by_contra hn; push Not at hn; nlinarith
  exact hC.1 ⟨h4, ve6_cpDepthOK (ve6_z36_v3 F hb3 hN3 hh hR hL) (ve6_not_crownB_v3 F h3 h50) t06 t35 t50⟩

/-! ## The open Props and the frontier -/

/-- **[FALSE, OB1VE7 (EXACT `q112_ve_ls_pos`, `⟪x₀ - x₂, x₃ - x₆⟫ = +264/25`); see `OB1VE7LG`] `OB1VE6L`:** on a V/E pair the V side has `⟪x₀ - x₂, x₃ - x₆⟫ ≤ 0` (the E side's `z₀ ≤ z₆` at its
`E₀`).  [SAMPLED, notes OB1VE6: strict on 6986 / 6986 V sides.] -/
def OB1VE6L : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → ⟪x 0 - x 2, x 3 - x 6⟫ ≤ 0) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 6⟫ ≤ 0)

/-- **[FALSE, OB1VE8 (Carbon A113 `q113_ve_h4_lt_h0`: `h₄ < h₀` with the tie `z₀ = z₅` at `v₃`; see `OB1VE8Tail`)] `OB1VE6Tail`:** on a V/E pair the V side has `VE6TailLet` (vacuous unless `h₄ < h₀`).  [No sampled
V/E pair has `h₄ < h₀`; notes OB1VE6.] -/
def OB1VE6Tail : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → VE6TailLet x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → VE6TailLet (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ve6_fac_of_parts (hR : OB1VE4Rim) (hL : OB1VE6L) (hT : OB1VE6Tail) : OB1VE4Fac := by
  intro x F hC hO hA hA'
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  obtain ⟨l1, l2⟩ := hL x F hC hO hA hA'
  obtain ⟨t1, t2⟩ := hT x F hC hO hA hA'
  exact ⟨fun h => ve6_fac_of_rim F h.1 (r1 h) (l1 h) (t1 h),
    fun h => ve6_fac_of_rim (Sym.sym24 F) h.2 (r2 h) (l2 h) (t2 h)⟩

/-- **The OB1 frontier without `OB1VE4Fac`:** `ee6_frontier_openOB1` with `OB1VE6L`, `OB1VE6Tail` in place of
`OB1VE4Fac` (the rim letter comes from `OB1VE5RimB2`). -/
theorem ve6_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE6PSigma) (hR : OB1EE6PMRim) (hVL : OB1VE6L) (hVTl : OB1VE6Tail)
    (hVB : OB1VE5RimB2) (hVT : OB1VE4Tie) : OpenOB1 :=
  ee6_frontier_openOB1 hT hW hM1 hM2 hE hS hR (ve6_fac_of_parts (ve5_rim_of_B2 hVB) hVL hVTl) hVB hVT

/-! ## One strict letter for both `OB1VE4Fac` and `OB1VE5RimB2` -/

/-- **The strict twin letter kills the chain:** `⟪x₀ - x₂, x₃ - x₆⟫ < 0` on the V side is `z'₀ < z'₆` at the twin's
`E₀'`, against the chain conjunct `z'₆ ≤ z'₀`. -/
theorem ve6_not_chain_of_L (hL : ⟪x 0 - x 2, x 3 - x 6⟫ < 0) : ¬ VE5Chain (x ∘ Sym.pi24) := by
  intro hc
  have h := hc.2.1
  have e : ⟪(x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 0, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 2⟫ =
      -⟪x 0 - x 2, x 3 - x 6⟫ := by
    rw [← inner_neg_left, neg_sub]; rfl
  rw [e] at h
  linarith

/-- **[FALSE, OB1VE7 (EXACT `q112_ve_ls_pos`, `⟪x₀ - x₂, x₃ - x₆⟫ = +264/25`); see `OB1VE7LG`, `OB1VE7LC`] `OB1VE6Ls`:** on a V/E pair the V side has `⟪x₀ - x₂, x₃ - x₆⟫ < 0` (the E side's `z₀ < z₆` at its
`E₀`).  [SAMPLED, notes OB1VE6: strict on 6986 / 6986 V sides.] -/
def OB1VE6Ls : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → ⟪x 0 - x 2, x 3 - x 6⟫ < 0) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 6⟫ < 0)

theorem ve6_L_of_Ls (h : OB1VE6Ls) : OB1VE6L := by
  intro x F hC hO hA hA'
  obtain ⟨a, b⟩ := h x F hC hO hA hA'
  exact ⟨fun p => (a p).le, fun p => (b p).le⟩

theorem ve6_rimB2_of_Ls (h : OB1VE6Ls) : OB1VE5RimB2 := by
  intro x F hC hO hA hA'
  obtain ⟨a, b⟩ := h x F hC hO hA hA'
  refine ⟨fun p => ve6_not_chain_of_L (a p), fun p => ?_⟩
  have hc := ve6_not_chain_of_L (b p)
  have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := funext ve5_pi24_pi24
  rwa [e] at hc

/-- **The OB1 frontier with one strict V/E letter:** `ee6_frontier_openOB1` with `OB1VE6Ls`, `OB1VE6Tail` in place
of `OB1VE4Fac` and `OB1VE5RimB2`. -/
theorem ve6_frontier2_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE6PSigma) (hR : OB1EE6PMRim) (hLs : OB1VE6Ls) (hVTl : OB1VE6Tail)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ve6_frontier_openOB1 hT hW hM1 hM2 hE hS hR (ve6_L_of_Ls hLs) hVTl (ve6_rimB2_of_Ls hLs) hVT

end Minimality.T24.Cell
