module

public import Minimality.FootView025
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

/-!
# The `V025 / N7` and `V025 / N5` general-`G` identities (Carbon A616–A617)

Proves in Lean's exact conventions (`FootView025.V025`, outward normals `F.N`, `F.f`):
- `(I2)` `⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) * Yf x 5 2 * (-H025 x)`
- `(N5)` `⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * Yf x 5 2 * (o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2))`
- `(I1)` `(1 + omega3 x) * A02 x - B02 x * (omega3 x * Yf x 5 0 - (Yf x 5 1 + Yf x 5 2 - 1)) = Yf x 5 2 * H025 x`
- Corollaries `⟪F.N 7, V025 x⟫ < 0 ↔ 0 < H025 x` and
  `0 < ⟪F.N 5, V025 x⟫ ↔ 1 / Yf x 5 0 < B02 x / A02 x` (under `0 < A02 x`)
- `pi24` mirror statements for `V046 x := V025 (x ∘ pi24)`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
open Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailK1aClose
open Minimality.TailK2Close Minimality.FootView025 Minimality.B17
open Minimality.C2E36 Minimality.TailR0Cells

namespace Minimality.V025N7

variable {x : Fin 7 → ℝ³}

noncomputable def H025 (x : Fin 7 → ℝ³) : ℝ :=
  (o5_of x + 1) * (Gm x 0 0 - Gm x 0 1) -
    (omega3 x * o5_of x - 1) * (Gm x 1 1 - Gm x 0 1) +
    (omega3 x + 1) * (Gm x 0 2 - Gm x 1 2)

noncomputable def A02 (x : Fin 7 → ℝ³) : ℝ :=
  Yf x 5 0 * (Gm x 0 0 - Gm x 0 1) -
    (Yf x 5 1 - 1) * (Gm x 1 1 - Gm x 0 1) +
    Yf x 5 2 * (Gm x 0 2 - Gm x 1 2)

noncomputable def B02 (x : Fin 7 → ℝ³) : ℝ :=
  Gm x 0 0 + Gm x 1 1 - 2 * Gm x 0 1

private theorem yf52_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have T := T24.M4.type24OfFac F
  have h52 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  rw [← (yf_obl F 5).2.2] at h52
  exact h52

private theorem yf50_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 0 := by
  have T := T24.M4.type24OfFac F
  have h50 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  rw [← (yf_obl F 5).1] at h50
  exact h50

private theorem yf30_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have T := T24.M4.type24OfFac F
  have h30 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  rw [← (yf_obl F 3).1] at h30
  exact h30

/-- Identity `(I2)`: `⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) * Yf x 5 2 * (-H025 x)`. -/
theorem inner_N7_V025 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) * Yf x 5 2 * (-H025 x) := by
  have hp_ne : oblX0 x 3 ≠ 0 := by
    have h30 := yf30_pos F
    rw [(yf_obl F 3).1] at h30
    exact h30.ne'
  have ev73 := b17_frep F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide),
    ← (yf_obl F 3).1, ← (yf_obl F 3).2.1, ← (yf_obl F 3).2.2] at ev73
  have hw := omega3_mul_X0 F
  rw [← (yf_obl F 3).1, ← (yf_obl F 3).2.1, ← (yf_obl F 3).2.2] at hw
  have h70 : (-F.f 7 (x 0)) = (1 + omega3 x) * (-F.f 7 (x 1)) := by
    have h1 : Yf x 3 0 * (-F.f 7 (x 0)) = (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
      linear_combination ev73
    have h2 : Yf x 3 0 * (-F.f 7 (x 0)) = Yf x 3 0 * ((1 + omega3 x) * (-F.f 7 (x 1))) := by
      rw [h1]
      linear_combination F.f 7 (x 1) * hw
    have hp' : Yf x 3 0 ≠ 0 := (yf30_pos F).ne'
    exact mul_left_cancel₀ hp' h2
  have hN7V : ⟪F.N 7, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * ((-F.f 7 (x 1)) - (-F.f 7 (x 0))) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * (-F.f 7 (x 1)) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * (-F.f 7 (x 1)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 7 0 1, F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub,
      F.inner_sub 7 6 1, F.zero 7 6 (by decide), zero_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hN7V, h70]
  unfold H025 A025 B025 delta012
  ring

/-- Identity `(N5)`: `⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * Yf x 5 2 * (o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2))`. -/
theorem inner_N5_V025 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, V025 x⟫ =
      (-F.f 5 (x 0)) * Yf x 5 2 * (o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2)) := by
  have hN5V : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hN5V]
  unfold A025 delta012
  ring

/-- Identity `(I1)`: `(1 + omega3 x) * A02 x - B02 x * (omega3 x * Yf x 5 0 - (Yf x 5 1 + Yf x 5 2 - 1)) = Yf x 5 2 * H025 x`. -/
theorem id_I1 (F : S0xFac 9 s0x_S24 x) :
    (1 + omega3 x) * A02 x - B02 x * (omega3 x * Yf x 5 0 - (Yf x 5 1 + Yf x 5 2 - 1)) =
      Yf x 5 2 * H025 x := by
  have hf_ne : Yf x 5 2 ≠ 0 := (yf52_pos F).ne'
  have ho5 : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp
  unfold A02 B02 H025
  linear_combination (Gm x 0 0 - Gm x 0 1 - (omega3 x * (Gm x 1 1 - Gm x 0 1))) * (-ho5)

/-- Relation `Yf x 5 0 * B02 x - A02 x = Yf x 5 2 * (o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2))`. -/
theorem d_mul_B02_sub_A02 (F : S0xFac 9 s0x_S24 x) :
    Yf x 5 0 * B02 x - A02 x =
      Yf x 5 2 * (o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2)) := by
  have hf_ne : Yf x 5 2 ≠ 0 := (yf52_pos F).ne'
  have ho5 : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp
  unfold B02 A02
  linear_combination -(Gm x 1 1 - Gm x 0 1) * ho5

/-- Corollary 1: `⟪F.N 7, V025 x⟫ < 0 ↔ 0 < H025 x`. -/
theorem inner_N7_V025_lt_zero_iff (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V025 x⟫ < 0 ↔ 0 < H025 x := by
  rw [inner_N7_V025 F]
  have h71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hf52 : 0 < Yf x 5 2 := yf52_pos F
  have hpos : 0 < (-F.f 7 (x 1)) * Yf x 5 2 := mul_pos h71 hf52
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : 0 ≤ (-F.f 7 (x 1)) * Yf x 5 2 * (-H025 x) := mul_nonneg hpos.le (neg_nonneg.mpr hn)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hpos (neg_neg_of_pos h)

/-- Corollary 2a (unconditional on `A02`): `0 < ⟪F.N 5, V025 x⟫ ↔ A02 x < Yf x 5 0 * B02 x`. -/
theorem inner_N5_V025_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 5, V025 x⟫ ↔ A02 x < Yf x 5 0 * B02 x := by
  rw [inner_N5_V025 F, mul_assoc, ← d_mul_B02_sub_A02 F]
  have h50 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  constructor
  · intro h
    have hsub := (mul_pos_iff.mp h).resolve_right (fun ⟨hc, _⟩ => by linarith) |>.2
    linarith
  · intro h
    exact mul_pos h50 (sub_pos.mpr h)

/-- Corollary 2b (with `0 < A02 x`): `0 < ⟪F.N 5, V025 x⟫ ↔ 1 / Yf x 5 0 < B02 x / A02 x`. -/
theorem inner_N5_V025_pos_iff_div (F : S0xFac 9 s0x_S24 x) (hA : 0 < A02 x) :
    0 < ⟪F.N 5, V025 x⟫ ↔ 1 / Yf x 5 0 < B02 x / A02 x := by
  rw [inner_N5_V025_pos_iff F]
  have hd : 0 < Yf x 5 0 := yf50_pos F
  rw [div_lt_div_iff₀ hd hA, one_mul, mul_comm]

/-! ### `pi24` mirror statements for `V046` -/

noncomputable def V046 (x : Fin 7 → ℝ³) : ℝ³ := V025 (x ∘ pi24)
noncomputable def H046 (x : Fin 7 → ℝ³) : ℝ := H025 (x ∘ pi24)
noncomputable def A06 (x : Fin 7 → ℝ³) : ℝ := A02 (x ∘ pi24)
noncomputable def B06 (x : Fin 7 → ℝ³) : ℝ := B02 (x ∘ pi24)

theorem inner_N7_V046_lt_zero_iff (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V046 x⟫ < 0 ↔ 0 < H046 x := by
  have h := inner_N7_V025_lt_zero_iff (sym24 F)
  simpa [V046, H046, sym24_N, show sig24 7 = 7 by decide] using h

theorem inner_N5_V046_pos_iff_div (F : S0xFac 9 s0x_S24 x) (hA : 0 < A06 x) :
    0 < ⟪F.N 5, V046 x⟫ ↔ 1 / Yf (x ∘ pi24) 5 0 < B06 x / A06 x := by
  have h := inner_N5_V025_pos_iff_div (sym24 F) hA
  simpa [V046, A06, B06, sym24_N, show sig24 5 = 5 by decide] using h


end Minimality.V025N7
