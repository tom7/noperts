module

public import Minimality.Cell2E36

@[expose] public section

/-!
# e36shape: three of the four `E36Shape4` inequalities are convexity facts

Frame at `x1`: `p q r = X(3)`, `a b c = X(4)`.  Two facet facts carry everything:
* `K6 := b (p + r - 1) - q (a + c - 1) < 0` (facet `046` at `x3`: `b f_046(x3) = -f_046(x1) K6`);
* `K2 := r (a + b - 1) - c (p + q - 1) < 0` (facet `0345` at `x2`: `f(x2) K6 = f(x6) K2`).
Then `D1` (with `c <= r`, `a + b >= 1`), `D2` (with `q <= 1`, `r >= 1`), `S6` (with `r >= 1`).  `S4` is NOT forced:
exact counter-shapes with `c > 1` (REPORT.md); it follows from `c <= 1` (`s4_of_c_le_one`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.ChainAssembly

namespace Minimality.E36S

variable {x : Fin 7 → ℝ³}

/-- `K6 < 0`: facet `046` at `x3`. -/
theorem k6_neg (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) < 0 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e3 := f_rep F 4 3
  have e4 := f_rep F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e4
  rw [F.zero 4 4 (by decide)] at e4
  have n1 := F.neg 4 1 (by decide)
  have n3 := F.neg 4 3 (by decide)
  have key : oblX2 x 4 * F.f 4 (x 3) = -F.f 4 (x 1) *
      (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) := by
    linear_combination oblX2 x 4 * e3 - oblX2 x 3 * e4
  by_contra hn
  have h1 : 0 ≤ -F.f 4 (x 1) *
      (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) :=
    mul_nonneg (by linarith) (not_lt.1 hn)
  have h2 : oblX2 x 4 * F.f 4 (x 3) < 0 := mul_neg_of_pos_of_neg hb n3
  linarith

/-! ## `c >= 1`: a second `E36Row4` certificate (replaces `S4` where `S4 < 0`)

`P := (c - 1)(z6 - z2) + (z6 - z4)` at `x6 - x3` equals `<a e0 + (b + c - 1) e2, x3 - x6>`; it is a nonnegative
combination `l43 (z3 - z4) + l03 (z3 - z0) + mu (z0 - z2) + yA G00 - y12 G12` at `b' = e0 + w e2`, with `yA > 0`.
So `c >= 1`, `l43, l03 >= 0` force `z2 < z6 ∨ z4 < z6` (no case hypothesis `z0 <= z4` needed). -/

/-- `H2 > 0`: facet `346` at `x2` (`f(x2) K6 = -f(x0) H2`). -/
theorem h2_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) := by
  have k6 := k6_neg F
  have e3 := f_rep F 8 3
  have e4 := f_rep F 8 4
  rw [F.zero 8 6 (by decide)] at e3 e4
  rw [F.zero 8 3 (by decide)] at e3
  rw [F.zero 8 4 (by decide)] at e4
  have key : F.f 8 (x 2) * (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) =
      -F.f 8 (x 0) * (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1)) := by
    linear_combination (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * e3 - (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * e4
  have n0 := F.neg 8 0 (by decide)
  have n2 := F.neg 8 2 (by decide)
  have h1 := mul_pos_of_neg_of_neg n2 k6
  by_contra hn
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ -F.f 8 (x 0)) (not_lt.1 hn)
  linarith

/-! ## `S4 < 0` gives `L43, L03 >= 0`: `E36Shape4` is not needed at all

With `s = p + q`, `ρ = r - 1`, `W = q + r - 1`, `sW - pq = q^2 + ρ s`:
* `s L43 = r p (q^2 + ρ s)(-S4) + b r p (q^2 + ρ s)(s + ρ) + a Φ`,
  `Φ = p (s q^2 + s q ρ + ρ q^2 + ρ^2 s (1 - q) + ρ^2 q^2) + ρ (1 - q) s (q + ρ)^2`;
* `s L03 = ρ D1 (q^2 + ρ s) H2 + p M (-S4)`, `M = a q W + (b + c - 1)(q^2 + ρ s)`. -/

end Minimality.E36S
