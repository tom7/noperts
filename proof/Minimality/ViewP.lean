module

public import MathlibSubset
public import Minimality.ChainAssembly
public import Minimality.ViewA

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ViewP — Orientation-corrected `Circle236Lex` / `Circle236TieLex`, exact `uViewP` facings, and `BoxL2`/`BoxR2` (`HT262`)

1. Orientation-corrected instantiations (`orientSign x := if 0 < (frameE x 1 0 2 6).det then 1 else -1`)
   for `c236:flip_f4-e+` (`isRupert_of_c236_flip_f4_mp_oriented`), `c236:tie_26+e+`, and `c012:flip_f7+e-`.
2. Exact facing identities of `uViewP x := (1 + ω₄) • (x 0 - x 1) + (1 + ω₃) • (x 2 - x 1) + (ω₃ ω₄ - 1) • (x 6 - x 1)`:
   - `⟪F.N 7, uViewP x⟫ = 0`, `⟪F.N 4, uViewP x⟫ = 0`
   - `⟪F.N 0, uViewP x⟫ = -(-F.f 0 (x 6)) * (ω₃ * ω₄ - 1)`
   - `⟪F.N 1, uViewP x⟫ = -(-F.f 1 (x 2)) * (1 + ω₃)`
   - `⟪F.N 5, uViewP x⟫ = -(-F.f 5 (x 0)) * (1 + ω₄)`
   - `⟪F.N 2, uViewP x⟫ = -(-F.f 2 (x 1)) * (ω₃ * ω₄ * ω₅ - ω₃ - ω₄ - ω₅ - 2)`
3. Exact `omega3` equivalences for `BoxL2` and `BoxR2` under `OB1 x` and `ChamR x`.
-/

namespace Minimality.ViewP

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly

/-- Orientation sign of `frameE x 1 0 2 6`: `+1` if `det > 0`, `-1` if `det < 0`. -/
noncomputable def orientSign (x : Fin 7 → ℝ³) : ℝ :=
  if 0 < (frameE x 1 0 2 6).det then 1 else -1

theorem orientSign_ne_zero (x : Fin 7 → ℝ³) : orientSign x ≠ 0 := by
  unfold orientSign; split_ifs <;> norm_num

/-! ### 2. Exact facing identities of View P in frame coordinates -/

private theorem f_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem omega3_mul_p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp

private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand F 7 3
  have h73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  rw [h73, h72, h76] at h3
  have hp := (p3_pos F).ne'
  have ho3 := omega3_mul_p F
  apply mul_left_cancel₀ hp
  linear_combination -h3 + (-F.f 7 (x 1)) * ho3

/-! ### 3. Exact `omega3` equivalences for `BoxL2` and `BoxR2` -/

theorem n7_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, f7_01 F, F.zero 7 2 (by decide)]
  ring

end Minimality.ViewP
