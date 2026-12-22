module

public import Minimality.A92
public import Minimality.A76
public import Minimality.G13Assembly2
public import Minimality.G10DUWire

@[expose] public section

set_option autoImplicit false

/-!
# A94: the rim-0125 normal certificate (Astra A90 sec. 1b), general facet statement

Facets of `s0x_S24`: `0:012, 1:016, 2:025, 3:0345, 4:046, 5:126, 6:235, 7:236, 8:346`.  Astra's `n0,n1,n2,n3,n5,n6` are
`F.N 0,1,2,3,5,6`; her `R = G^-1 (1,1,-m)^T` is the physical normal `F.N 2` of facet 025, and `n_l(R)` is `<F.N l, F.N 2>`
(`R_A > 0, R_B > 0, R_C < 0` are `n5(R) < 0, n1(R) < 0, n0(R) > 0`).
Lex view `(N2, E - kappa (x5 - x0), 0)`, `E = x5 - x2`, rim `0,1,2,5`, up `{0,2}`, down `{1,3,5,6}`.
-/

namespace Minimality.A94

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

/-- the tilt constant `kappa = |E|^2 / (2 (|E.N| + 1))` -/
noncomputable def kapT (E N : ℝ³) : ℝ := ⟪E, E⟫ / (2 * (|⟪E, N⟫| + 1))

theorem kap_pos {E N : ℝ³} (h : 0 < ⟪E, E⟫) : 0 < kapT E N := by
  unfold kapT; positivity

/-- `E . (E - kappa N) > 0` -/
theorem tilt_pos {E N : ℝ³} (h : 0 < ⟪E, E⟫) : 0 < ⟪E, E - kapT E N • N⟫ := by
  have hk := kap_pos (N := N) h
  have h1 : kapT E N * |⟪E, N⟫| ≤ ⟪E, E⟫ / 2 := by
    unfold kapT
    have : 0 < 2 * (|⟪E, N⟫| + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ this (by norm_num)]
    nlinarith [abs_nonneg ⟪E, N⟫]
  rw [inner_sub_right, real_inner_smul_right]
  have := neg_abs_le ⟪E, N⟫
  have h2 := le_abs_self ⟪E, N⟫
  nlinarith

open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.A65 Minimality.A66 Minimality.A70

end Minimality.A94
