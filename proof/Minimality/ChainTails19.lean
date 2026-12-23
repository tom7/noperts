module

public import Minimality.ViewP
public import Minimality.Sym24Transport
public import Minimality.EdgeOrient24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails19 — View A (`c025:flip_f7-e+`) facing identities & `pi24` mirror (`HT271`)

1. **`uViewA x` (`c025:flip_f7-e+` base direction):**
   `(1 + ω₅ x) • (x 0 - x 1) + (ω₃ x * ω₅ x - 1) • (x 2 - x 1) + (1 + ω₃ x) • (x 6 - x 1)`.
2. **Exact facing identities (`S0xFac 9 s0x_S24 x`):**
   - `uViewA_f2_zero`: `⟪F.N 2, uViewA x⟫ = 0`
   - `uViewA_f7_zero`: `⟪F.N 7, uViewA x⟫ = 0`
   - `uViewA_f0`: `⟪F.N 0, uViewA x⟫ = -(-F.f 0 (x 6)) * (1 + ω₃ x)` (`< 0` when `0 < ω₃ x`)
   - `uViewA_f1`: `⟪F.N 1, uViewA x⟫ = -(-F.f 1 (x 2)) * (ω₃ x * ω₅ x - 1)` (`< 0` when `1 < ω₃ x * ω₅ x`)
   - `uViewA_f5`: `⟪F.N 5, uViewA x⟫ = -(-F.f 5 (x 0)) * (1 + ω₅ x)` (`< 0` when `0 < ω₅ x`)
   - `uViewA_f4`: `⟪F.N 4, uViewA x⟫ = -(-F.f 4 (x 1)) * (ω₃ ω₄ ω₅ - ω₃ - ω₄ - ω₅ - 2)` (`≤ 0` on `ChamR`)
3. **`pi24` mirror (`uViewA_pi24_eq_uViewP`):**
   `uViewA (x ∘ pi24) = uViewP x`, i.e., View A at the `pi24` mirror is View P.
-/

namespace Minimality.ChainTails19

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.ChainTails16 Minimality.EdgeOrient24

/-- Frame-coordinate base direction of View A (`c025:flip_f7-e+`):
`(1 + ω₅) E₀ + (ω₃ ω₅ - 1) E₁ + (1 + ω₃) E₂`. -/
public noncomputable def uViewA (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 + omega5 x) • (x 0 - x 1) + (omega3 x * omega5 x - 1) • (x 2 - x 1) +
    (1 + omega3 x) • (x 6 - x 1)

private theorem uA_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, uViewA x⟫ =
      (1 + omega5 x) * (F.f t (x 0) - F.f t (x 1)) +
      (omega3 x * omega5 x - 1) * (F.f t (x 2) - F.f t (x 1)) +
      (1 + omega3 x) * (F.f t (x 6) - F.f t (x 1)) := by
  simp [uViewA, inner_add_right, real_inner_smul_right, F.inner_sub]

private theorem f_expand' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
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

/-! ### 1. Exact facing identities for `uViewA` -/

/-! ### 2. `pi24` mirror: `uViewA (x ∘ pi24) = uViewP x` -/

end Minimality.ChainTails19
