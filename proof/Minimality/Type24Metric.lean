module

public import Minimality.Type24Cap

@[expose] public section

/-!
# Type 24 at every metric: depth covectors and the cap-edge crossings (§20.1, 20.2, 20.6, 20.8)

`FEWER-FACES-PROOFS.md` §20 (refereed 2026-10-22).  The depth at a view `d` is `⟪·, d⟫` (`K`'s
own metric); in oblique coordinates at `1` it is `z(v) = z(1) + u · X(v)`, with the **depth
covector** `u = G d = (⟪e_a, d⟫, ⟪e_b, d⟫, ⟪e_c, d⟫)`.

* **Proposition 20.1 (a)** (`fails4_iff_covFails`): a 4-corner test fails at a view `d` iff its
  rim fails for the covector depths `covDepth` at `u = G d` (`CovFails`, X-only).
* **Lemma 20.2 (b), the dip mechanism** (`isCyclicUnimodal_of_noDip`): a cycle whose corner `0`
  is below a neighbour and whose path `1, …, k − 1` has no interior strict local minimum (no
  *dip*) is cyclically unimodal.  Rupert form for a cap-edge crossing, at `K`'s own metric
  with no radius (`isRupert_capEdge_noDip`; the rim data `CapRim0`, i.e. `CapRim` without the
  radius `δ` and the step conditions).  This strengthens `isRupert_capEdge_frame`.
* **Lemma 20.2 (c)** (`mid3_not_dip`): with `3` in the plane of `0, 4, 5` opposite `0`, and
  `z0 < min (z4, z5)`, the corner `3` is not a weak local minimum; for a rim with three far
  corners only `4` and `5` can then dip (`isRupert_capEdge_mid3`).
* **Acute-safety and Lemma 20.2 (a)** (`AcuteSafe`, `acuteSafe_four`): a cap edge is
  *acute-safe* if, for every column `(g_x, h_xy, h_xw)` with `g_x > 0` and `h_xy > 0` or
  `h_xw > 0`, its rim depths `g_x X_x + h_xy X_y + h_xw X_w` are cyclically unimodal (when
  distinct).  This is an X-only property.  A cap edge with a single far corner `r`
  (`X_y(r) + X_w(r) > 1`, from the rim, `capRim_far_sum`) is acute-safe.
  `isRupert_capEdge_acuteSafe` is the Rupert form at `K`'s own metric.
* **Type 24** (`Type24.SafeE2`, `SafeE6`, `SafeE0`: a cap-edge rim with an acute-safe far path;
  `Type24.safeE2_of_four` and relatives: a single far corner suffices; `isRupert_type24_safeE2`
  and relatives).  **Theorem 20.8** (`isRupert_type24_two_safe`): with two acute-safe cap edges,
  a type-24 point set with some face angle at `1` acute is Rupert, at every metric (no
  neighbourhood of the corner); so a non-Rupert one has all three angles at `1` right or obtuse
  (`Type24.obtuse_of_two_safe`, Conjecture A for these classes).
* **Lemma 20.6** (`Type24.s0_e05_corner`, Rupert form `isRupert_s0_e05_corner`): at an exact
  corner in `C̄`, `S_0 = 025/046` with the rim `(0, 2, 3, 6)` and the edge crossing
  `E_05 = 025/0345-0` (view `x 5 − x 0`) with the rim `(2, 5, q, 6)` do not both fail, under
  (i), (ii).

`E_05`'s mirror `E_04` is `Type24.s0_e04_corner`, `isRupert_s0_e04_corner`.  Not formalized:
Proposition 20.1 (c), (d) (the general-metric pencil on circle 2), and the
converse half-space statement of 20.1 (every `u` with `u · d > 0` is `G d` for some positive
definite `G`; it shows that the X-only conditions are exact, which soundness does not need), the
LP that decides acute-safety for rims with two or three far corners (`AcuteSafe` is a hypothesis
there), 20.6 near the corner (its Cramer radius) and the class counts.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Proposition 20.1 (a): failure depends on the depth covector only -/

/-- The depth of the label `v` for the covector `u = (ua, ub, uc)`, in oblique coordinates
`(Xa, Xb, Xc)`, up to the depth of the frame origin. -/
def covDepth (Xa Xb Xc : Fin 7 → ℝ) (ua ub uc : ℝ) (v : Fin 7) : ℝ :=
  Xa v * ua + Xb v * ub + Xc v * uc

/-- The closed failure of a 4-corner rim with diagonals `{d₀, d₁}`, `{e₀, e₁}` for the covector
`(ua, ub, uc)` (X-only). -/
def CovFails (Xa Xb Xc : Fin 7 → ℝ) (ua ub uc : ℝ) (d₀ d₁ e₀ e₁ : Fin 7) : Prop :=
  max (covDepth Xa Xb Xc ua ub uc d₀) (covDepth Xa Xb Xc ua ub uc d₁) ≤
      min (covDepth Xa Xb Xc ua ub uc e₀) (covDepth Xa Xb Xc ua ub uc e₁) ∨
    max (covDepth Xa Xb Xc ua ub uc e₀) (covDepth Xa Xb Xc ua ub uc e₁) ≤
      min (covDepth Xa Xb Xc ua ub uc d₀) (covDepth Xa Xb Xc ua ub uc d₁)

/-! ### Lemma 20.2 (b): unimodal unless a far corner dips -/

/-! ### The rim of a cap-edge crossing, without a radius -/

/-! ### Acute-safety and Lemma 20.2 (a) -/

/-! ### The far corner of a 4-corner cap-edge rim -/

/-! ### Type 24: the three cap edges -/

namespace Type24

variable {x : Fin 7 → ℝ³}

variable (T : Type24 x)
include T

end Type24

/-! ### Lemma 20.6: `S_0` and the edge crossing along `05` at the exact corner -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

end Minimality

end
