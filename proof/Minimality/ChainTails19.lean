module

public import Minimality.ViewP
public import Minimality.Sym24Transport
public import Minimality.ChainTails18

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
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.ChainTails17 Minimality.EdgeOrient24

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

private theorem f7_01' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand' F 7 3
  have h73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  rw [h73, h72, h76] at h3
  have hp : Yf x 3 0 ≠ 0 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 3
    rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
    exact ((Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)).ne'
  have ho3 : omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 3
    have ho : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
    rw [ho]; field_simp
  apply mul_left_cancel₀ hp
  linear_combination -h3 + (-F.f 7 (x 1)) * ho3

private theorem f4_21' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand' F 4 4
  have h44 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  rw [h44, h40, h46] at h4
  have hb := (ViewA.b4_pos F).ne'
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  apply mul_left_cancel₀ hb
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem f2_61' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = -omega5 x * (-F.f 2 (x 1)) := by
  have h5 := f_expand' F 2 5
  have h25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have h20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  rw [h25, h20, h22] at h5
  have hf : Yf x 5 2 ≠ 0 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 5
    rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
    exact ((Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)).ne'
  have ho5 : omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 5
    have ho : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob]
    rw [ho]; field_simp
  apply mul_left_cancel₀ hf
  linear_combination -h5 + (-F.f 2 (x 1)) * ho5

/-! ### 1. Exact facing identities for `uViewA` -/

public theorem uViewA_f2_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, uViewA x⟫ = 0 := by
  rw [uA_inner, f2_61' F, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  ring

public theorem uViewA_f7_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, uViewA x⟫ = 0 := by
  rw [uA_inner, f7_01' F, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  ring

public theorem uViewA_f0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, uViewA x⟫ = -(-F.f 0 (x 6)) * (1 + omega3 x) := by
  rw [uA_inner, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  ring

public theorem uViewA_f1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, uViewA x⟫ = -(-F.f 1 (x 2)) * (omega3 x * omega5 x - 1) := by
  rw [uA_inner, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

public theorem uViewA_f5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, uViewA x⟫ = -(-F.f 5 (x 0)) * (1 + omega5 x) := by
  rw [uA_inner, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

public theorem uViewA_f4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, uViewA x⟫ =
      -(-F.f 4 (x 1)) * (omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2) := by
  rw [uA_inner, F.zero 4 0 (by decide), F.zero 4 6 (by decide), f4_21' F]
  ring

public theorem uViewA_f0_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (ho3 : 0 < omega3 x) :
    ⟪F.N 0, uViewA x⟫ < 0 := by
  rw [uViewA_f0 F]
  have h6 : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  nlinarith

public theorem uViewA_f1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (ho35 : 1 < omega3 x * omega5 x) :
    ⟪F.N 1, uViewA x⟫ < 0 := by
  rw [uViewA_f1 F]
  have h2 : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  nlinarith

public theorem uViewA_f5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (ho5 : 0 < omega5 x) :
    ⟪F.N 5, uViewA x⟫ < 0 := by
  rw [uViewA_f5 F]
  have h0 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  nlinarith

public theorem uViewA_f4_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hDelta : 0 ≤ omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2) :
    ⟪F.N 4, uViewA x⟫ ≤ 0 := by
  rw [uViewA_f4 F]
  have h1 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  nlinarith

/-! ### 2. `pi24` mirror: `uViewA (x ∘ pi24) = uViewP x` -/

private theorem yf_pi24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    Yf (x ∘ pi24) i 0 = Yf x (pi24 i) 0 ∧
    Yf (x ∘ pi24) i 1 = Yf x (pi24 i) 2 ∧
    Yf (x ∘ pi24) i 2 = Yf x (pi24 i) 1 := by
  let F' := sym24 F
  have h5 := f_expand' F' 5 i
  have h1 := f_expand' F' 1 i
  have h0 := f_expand' F' 0 i
  have h5_0 : F'.f 5 ((x ∘ pi24) 2) - F'.f 5 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 5 2 (by decide), F'.zero 5 1 (by decide), sub_self]
  have h5_6 : F'.f 5 ((x ∘ pi24) 6) - F'.f 5 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 5 6 (by decide), F'.zero 5 1 (by decide), sub_self]
  have h5_d : F'.f 5 ((x ∘ pi24) 0) - F'.f 5 ((x ∘ pi24) 1) ≠ 0 := by
    rw [F'.zero 5 1 (by decide), sub_zero]; exact (F'.neg 5 0 (by decide)).ne
  rw [h5_0, h5_6] at h5; simp only [mul_zero, add_zero] at h5
  have h1_0 : F'.f 1 ((x ∘ pi24) 0) - F'.f 1 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 1 0 (by decide), F'.zero 1 1 (by decide), sub_self]
  have h1_6 : F'.f 1 ((x ∘ pi24) 6) - F'.f 1 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 1 6 (by decide), F'.zero 1 1 (by decide), sub_self]
  have h1_d : F'.f 1 ((x ∘ pi24) 2) - F'.f 1 ((x ∘ pi24) 1) ≠ 0 := by
    rw [F'.zero 1 1 (by decide), sub_zero]; exact (F'.neg 1 2 (by decide)).ne
  rw [h1_0, h1_6] at h1; simp only [mul_zero, zero_add, add_zero] at h1
  have h0_0 : F'.f 0 ((x ∘ pi24) 0) - F'.f 0 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 0 0 (by decide), F'.zero 0 1 (by decide), sub_self]
  have h0_2 : F'.f 0 ((x ∘ pi24) 2) - F'.f 0 ((x ∘ pi24) 1) = 0 := by
    rw [F'.zero 0 2 (by decide), F'.zero 0 1 (by decide), sub_self]
  have h0_d : F'.f 0 ((x ∘ pi24) 6) - F'.f 0 ((x ∘ pi24) 1) ≠ 0 := by
    rw [F'.zero 0 1 (by decide), sub_zero]; exact (F'.neg 0 6 (by decide)).ne
  rw [h0_0, h0_2] at h0; simp only [mul_zero, zero_add] at h0
  -- Compare with `F` at `pi24 i` using `sig24 5 = 5`, `sig24 1 = 0`, `sig24 0 = 1`:
  have g5 := f_expand' F 5 (pi24 i)
  have g0 := f_expand' F 0 (pi24 i)
  have g1 := f_expand' F 1 (pi24 i)
  have g5_2 : F.f 5 (x 2) - F.f 5 (x 1) = 0 := by rw [F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
  have g5_6 : F.f 5 (x 6) - F.f 5 (x 1) = 0 := by rw [F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
  rw [g5_2, g5_6] at g5; simp only [mul_zero, add_zero] at g5
  have g0_0 : F.f 0 (x 0) - F.f 0 (x 1) = 0 := by rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
  have g0_2 : F.f 0 (x 2) - F.f 0 (x 1) = 0 := by rw [F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  rw [g0_0, g0_2] at g0; simp only [mul_zero, zero_add] at g0
  have g1_0 : F.f 1 (x 0) - F.f 1 (x 1) = 0 := by rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
  have g1_6 : F.f 1 (x 6) - F.f 1 (x 1) = 0 := by rw [F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
  rw [g1_0, g1_6] at g1; simp only [mul_zero, zero_add, add_zero] at g1
  have s5 : F'.f 5 ((x ∘ pi24) i) - F'.f 5 ((x ∘ pi24) 1) = F.f 5 (x (pi24 i)) - F.f 5 (x 1) := rfl
  have s50 : F'.f 5 ((x ∘ pi24) 0) - F'.f 5 ((x ∘ pi24) 1) = F.f 5 (x 0) - F.f 5 (x 1) := rfl
  have s1 : F'.f 1 ((x ∘ pi24) i) - F'.f 1 ((x ∘ pi24) 1) = F.f 0 (x (pi24 i)) - F.f 0 (x 1) := rfl
  have s12 : F'.f 1 ((x ∘ pi24) 2) - F'.f 1 ((x ∘ pi24) 1) = F.f 0 (x 6) - F.f 0 (x 1) := rfl
  have s0 : F'.f 0 ((x ∘ pi24) i) - F'.f 0 ((x ∘ pi24) 1) = F.f 1 (x (pi24 i)) - F.f 1 (x 1) := rfl
  have s06 : F'.f 0 ((x ∘ pi24) 6) - F'.f 0 ((x ∘ pi24) 1) = F.f 1 (x 2) - F.f 1 (x 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ h5_d
    rw [← h5, s5, g5, ← s50]
  · apply mul_right_cancel₀ h1_d
    rw [← h1, s1, g0, ← s12]
  · apply mul_right_cancel₀ h0_d
    rw [← h0, s0, g1, ← s06]

public theorem omega_pi24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 (x ∘ pi24) = omega3 x ∧ omega4 (x ∘ pi24) = omega5 x ∧ omega5 (x ∘ pi24) = omega4 x := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have o3' : omega3 (x ∘ pi24) = (Yf (x ∘ pi24) 3 1 + Yf (x ∘ pi24) 3 2 - 1) / Yf (x ∘ pi24) 3 0 := by
    simp [omega3, Yf, frameY_eq_obl hE' 3]
  have o3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
    simp [omega3, Yf, frameY_eq_obl hE 3]
  have o4' : omega4 (x ∘ pi24) = (Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 2 - 1) / Yf (x ∘ pi24) 4 1 := by
    simp [omega4, Yf, frameY_eq_obl hE' 4]
  have o5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    simp [omega5, Yf, frameY_eq_obl hE 5]
  have o5' : omega5 (x ∘ pi24) = (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) / Yf (x ∘ pi24) 5 2 := by
    simp [omega5, Yf, frameY_eq_obl hE' 5]
  have o4 : omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    simp [omega4, Yf, frameY_eq_obl hE 4]
  have y3 := yf_pi24 F 3
  have y4 := yf_pi24 F 4
  have y5 := yf_pi24 F 5
  have p3 : pi24 3 = 3 := by decide
  have p4 : pi24 4 = 5 := by decide
  have p5 : pi24 5 = 4 := by decide
  rw [p3] at y3; rw [p4] at y4; rw [p5] at y5
  refine ⟨?_, ?_, ?_⟩
  · rw [o3', o3, y3.1, y3.2.1, y3.2.2]; ring
  · rw [o4', o5, y4.1, y4.2.1, y4.2.2]
  · rw [o5', o4, y5.1, y5.2.1, y5.2.2]

/-- **View A at the `pi24` mirror equals View P:** `uViewA (x ∘ pi24) = uViewP x`. -/
public theorem uViewA_pi24_eq_uViewP {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    uViewA (x ∘ pi24) = uViewP x := by
  obtain ⟨ho3, _, ho5⟩ := omega_pi24 F
  dsimp [uViewA, uViewP]
  have p0 : pi24 0 = 0 := by decide
  have p1 : pi24 1 = 1 := by decide
  have p2 : pi24 2 = 6 := by decide
  have p6 : pi24 6 = 2 := by decide
  rw [p0, p1, p2, p6, ho3, ho5]
  abel

end Minimality.ChainTails19