import Minimality.Cell1E5T6

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T Minimality.Cell1E5T6

namespace Minimality.Cell1E5T6c

variable {x : Fin 7 → ℝ³}

/-- Depth failure rows at `u(t) = (-1, L, t)`, in the coefficients of `(g00,g11,g22,h01,h02,h12)`. -/
noncomputable def E46 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  oblX0 x 4 * G00 x - oblX2 x 4 * L * G11 x + (1 - oblX6 x 4) * t * G22 x
    + (oblX0 x 4 * L - oblX2 x 4) * h01 x + ((1 - oblX6 x 4) + oblX0 x 4 * t) * h02 x
    + (oblX2 x 4 * t - (1 - oblX6 x 4) * L) * h12 x

noncomputable def E24 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  -oblX0 x 4 * G00 x - (1 - oblX2 x 4) * L * G11 x + oblX6 x 4 * t * G22 x
    + (-(1 - oblX2 x 4) - oblX0 x 4 * L) * h01 x + (oblX6 x 4 - oblX0 x 4 * t) * h02 x
    + ((1 - oblX2 x 4) * t - oblX6 x 4 * L) * h12 x

noncomputable def E34 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  (oblX0 x 3 - oblX0 x 4) * G00 x - (oblX2 x 3 - oblX2 x 4) * L * G11 x
    + (oblX6 x 4 - oblX6 x 3) * t * G22 x
    + ((oblX0 x 3 - oblX0 x 4) * L - (oblX2 x 3 - oblX2 x 4)) * h01 x
    + ((oblX6 x 4 - oblX6 x 3) + (oblX0 x 3 - oblX0 x 4) * t) * h02 x
    + ((oblX2 x 3 - oblX2 x 4) * t - (oblX6 x 4 - oblX6 x 3) * L) * h12 x

theorem inner_cv3 (y : ℝ³) (L t ε : ℝ) :
    ⟪y, capView x (-1) L (t + ε)⟫ = ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫ := by
  simp only [capView, inner_add_right, real_inner_smul_right]; ring

theorem ev_pos3 (y : ℝ³) (L t : ℝ) (h : 0 < ⟪y, capView x (-1) L t⟫) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, capView x (-1) L (t + ε)⟫ := by
  have hc : Continuous (fun ε : ℝ => ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫) (𝓝 0)
      (𝓝 (⟪y, capView x (-1) L t⟫)) := by simpa using hc.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))] with ε hε
  rw [inner_cv3]; exact hε

end Minimality.Cell1E5T6c
