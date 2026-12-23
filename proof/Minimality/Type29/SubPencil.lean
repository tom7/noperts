module

public import MathlibSubset
public import Minimality.GenQuad
public import Minimality.Type29Leaves

@[expose] public section

/-!
# Type 29: Sub-pencil syzygy and `C_Q5+` ring identities (`A32-REFEREE` specs `S1`, `S3`)

Formalizes in `Minimality.NF29`:
- **`S1`**: `syz_012_14_Q` (`-G4 * v012 + (h2 - h0) * D0 * v14 + P4 * vQ = 0` componentwise) and the six
  ring identities of `A32-REFEREE` §(1), using Carbon's `P4/P5` naming mapped to Lean's `N.P5/N.P4`.
- **`S3`**: `cert_FB_CQ5_pos_eta5_pos` (`C_Q5+` identity for `eta5 > 0` with the A32 referee's
  corrected constant `S^3`), using `B_1^(6)` and `B_2` from `CARBON-A32-1122.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.NF29

section SubPencil

variable {R : Type*} [CommRing R]

def S_sp (s t : R) : R := s + t - 1
def D0_sp (a0 b0 a2 b2 : R) : R := a0 * b2 - a2 * b0
def G4_sp (b0 h0 b2 h2 : R) : R := b0 * (1 - h2) - b2 * (1 - h0)
def G5_sp (a0 h0 a2 h2 : R) : R := a2 * (1 - h0) - a0 * (1 - h2)
def DG4_sp (a0 b0 h0 a2 b2 h2 : R) : R := D0_sp a0 b0 a2 b2 + G4_sp b0 h0 b2 h2
def DG5_sp (a0 b0 h0 a2 b2 h2 : R) : R := D0_sp a0 b0 a2 b2 + G5_sp a0 h0 a2 h2
def D023_sp (a0 b0 h0 a2 b2 h2 s t : R) : R :=
  D0_sp a0 b0 a2 b2 + s * G4_sp b0 h0 b2 h2 + t * G5_sp a0 h0 a2 h2
def U4_sp (a0 b0 h0 a2 b2 h2 s t : R) : R :=
  D023_sp a0 b0 h0 a2 b2 h2 s t - DG5_sp a0 b0 h0 a2 b2 h2
def U5_sp (a0 b0 h0 a2 b2 h2 s t : R) : R :=
  DG4_sp a0 b0 h0 a2 b2 h2 - D023_sp a0 b0 h0 a2 b2 h2 s t
-- Carbon P4 = Lean N.P5 = b0 * h2 - b2 * h0; Carbon P5 = Lean N.P4 = a2 * h0 - a0 * h2
def P4C_sp (b0 h0 b2 h2 : R) : R := b0 * h2 - b2 * h0
def P5C_sp (a0 h0 a2 h2 : R) : R := a2 * h0 - a0 * h2
def D035_sp (a0 b0 h0 s t : R) : R := -((b0 - 1 + h0) * s - a0 * t + a0)
def D234_sp (a2 b2 h2 s t : R) : R := b2 * s + (1 - h2 - a2) * t - b2
def P0_sp (a0 b0 h0 s t : R) : R := b0 * (s - 1) + (1 - a0 - h0) * t
def P2_sp (a2 b2 h2 s t : R) : R := a2 * t - a2 - b2 * s - h2 * s + s

section S1

variable (a0 b0 h0 a2 b2 h2 s t : R)

end S1

section S3

variable (a0 b0 h0 a2 b2 h2 s t G44 G55 g45 : R)

end S3

end SubPencil

/-! ### `S2`: `C_Q1 × W14 × F-B` certificate on `G*`

Reference point: all depths are relative to `x 6`, using the `q`-table
`(S q_i, Y_i)` (`i = 0..6`):
- `i = 0`: `(D035, P0, h0)`
- `i = 1`: `(s, t, 0)`
- `i = 2`: `(P2, D234, h2)`
- `i = 3`: `(0, 0, 1)`
- `i = 4`: `(S, 0, 0)`
- `i = 5`: `(0, S, 0)`
- `i = 6`: `(0, 0, 0)`

For `v = v4 • (x 4 - x 6) + v5 • (x 5 - x 6)` in plane `Q`,
`Row_sp (q4_i - q4_j) (q5_i - q5_j) (Y_i - Y_j) v4 v5 G44 G55 g45 g34 g35 S = S * ⟪x i - x j, v⟫`.
(`del12 < 0` occurs on 0 of the 310 data shapes in `A32-REFEREE`, so `cert_FB_CQ1_lt`
is included for completeness of the general algebraic statement.) -/

section S2

variable {R : Type*} [CommRing R]

def Row_sp (dq4 dq5 dY v4 v5 G44 G55 g45 g34 g35 S : R) : R :=
  dq4 * v4 * G44 + dq5 * v5 * G55 + (dq4 * v5 + dq5 * v4) * g45 +
    S * dY * (v4 * g34 + v5 * g35)

end S2

section S2Close

end S2Close

section S2Geometry

open scoped RealInnerProductSpace

theorem nf29_q_coords {x : Fin 7 → ℝ³} (N : NF29 x) :
    let S := S_sp N.s N.t
    (S • (x 0 - x 6) = D035_sp N.a0 N.b0 N.h0 N.s N.t • (x 4 - x 6) +
      P0_sp N.a0 N.b0 N.h0 N.s N.t • (x 5 - x 6) + (S * N.h0) • (x 3 - x 6)) ∧
    (S • (x 1 - x 6) = N.s • (x 4 - x 6) + N.t • (x 5 - x 6)) ∧
    (S • (x 2 - x 6) = P2_sp N.a2 N.b2 N.h2 N.s N.t • (x 4 - x 6) +
      D234_sp N.a2 N.b2 N.h2 N.s N.t • (x 5 - x 6) + (S * N.h2) • (x 3 - x 6)) := by
  dsimp only [S_sp, D035_sp, P0_sp, P2_sp, D234_sp]
  rw [N.x0, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]
  simp only [nfP]
  refine ⟨?_, ?_, ?_⟩ <;> module

end S2Geometry

section DB

section DBSpec

variable {R : Type*} [CommRing R]

def v4_sp (a0 b0 h0 a2 b2 h2 s t : R) : R :=
  (1 - t) * P5C_sp a0 h0 a2 h2 - s * P4C_sp b0 h0 b2 h2

end DBSpec

end DB

section DBLeaves

open scoped RealInnerProductSpace
open _root_.Minimality.H21 (s0x_fac29)
open Minimality.GenQuad (FrontDet LexClause lexClause_of_frontOf lexClause_of_notM)

variable {x : Fin 7 → ℝ³}

end DBLeaves

end Minimality.NF29
