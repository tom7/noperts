module

public import MinimalityExtra.NearSide.KroneckerSixBox

/-!
# One wrong sign on the near side: the polynomials for the angle to `x (3 + j)`

The numbers of the shape are fractions in six variables `p f h y r s` in the unit cube: `p = 1 - v`, `f = 1 / (1 + u - v)`, `h = 1 / (1 + μ)`,
`γ = p f h y`, `Q / (1 + Q) = r p γ`, `g = s p f (1 - h)`. A certificate for a box is a combination of functions with Bernstein coefficients `≥ 0`.
-/

@[expose] public section

namespace MinimalityExtra.NearSideY

open KroneckerSixBox
open KroneckerFiveBox (Pol)

/-- The names of the letters. -/
inductive Lt where
  | p | c | u | v | P | Q | g | o | tau | mu | rr | rp | L | W | xn | xd | de | Z0 | e | h | ga | al | be
deriving DecidableEq

abbrev xp : Pol Ix := .var .a
abbrev xf : Pol Ix := .var .b
abbrev xh : Pol Ix := .var .c
abbrev xy : Pol Ix := .var .d
abbrev xt : Pol Ix := .var .r
abbrev xg : Pol Ix := .var .e
abbrev one : Pol Ix := .num 1

/-- `1 - th p ga` -/
def den : Pol Ix := one - xp * xp * xf * xh * xy * xt
/-- `1 - p f`. -/
def al : Pol Ix := one - xp * xf
/-- The numerators of `L`, `Z₀`, `e`, `W`. -/
def Ln : Pol Ix := (one - xh) * den - xh * xp * xy * xt * (xp * xf * xh + al)
def Zn : Pol Ix := den + xg * (one - xh) * xp * xp * xf * xf * xh * xy
def En : Pol Ix := Zn - xp * xf * xh * xy
def Wn : Pol Ix := En * Zn - Ln * (xp * xf * xf * xy)

/-- The letters as fractions. -/
def sig : Lt → Fr
  | .p => ⟨one, 1, 0, 0, 0, 0⟩
  | .h => ⟨one, 0, 0, 1, 0, 0⟩
  | .c => ⟨one, 0, -1, 0, 0, 0⟩
  | .u => ⟨al, 0, -1, 0, 0, 0⟩
  | .v => ⟨one - xp, 0, 0, 0, 0, 0⟩
  | .P => ⟨one - xf, 0, -1, 0, 0, 0⟩
  | .ga => ⟨one, 1, 1, 1, 1, 0⟩
  | .Q => ⟨xt, 2, 1, 1, 1, 1⟩
  | .o => ⟨one, 1, 1, 1, 1, 1⟩
  | .g => ⟨xg * (one - xh), 1, 1, 0, 0, 0⟩
  | .tau => ⟨one - xp * xf * xh * xy, -1, -1, -1, -1, 0⟩
  | .mu => ⟨one - xh, 0, 0, -1, 0, 0⟩
  | .rr => ⟨al, -1, -1, -1, 0, 0⟩
  | .rp => ⟨one, -1, 0, -1, 0, 0⟩
  | .L => ⟨Ln, 0, 0, -1, 0, 1⟩
  | .Z0 => ⟨Zn, 0, 0, 0, 0, 1⟩
  | .e => ⟨En, 0, 0, 0, 0, 1⟩
  | .W => ⟨Wn, 0, -1, 0, 0, 2⟩
  | .xn => ⟨Wn + Ln * (xt * xp * xf * xf * xy), 1, -1, 0, 0, 2⟩
  | .xd => ⟨al * xh * Wn + xf * xf * (Ln * den), 0, -2, -1, 0, 2⟩
  | .de => ⟨den - al * xt * xp * xy * xh, 1, 0, 0, 0, 1⟩
  | .al => ⟨al, 0, 0, 0, 0, 0⟩
  | .be => ⟨one - xh, 1, 1, 0, 0, 0⟩

abbrev V (i : Lt) : Pol Lt := .var i
abbrev N1 : Pol Lt := .num 1

/-- The heights `A`, `S = i₀ - g`, and the bounds `E0`, `NN` of the product row. -/
def t : Pol Lt := V .tau + V .g
def S (a b : Pol Lt) : Pol Lt := t * a + b
def A (D a d : Pol Lt) : Pol Lt := t * D + V .g * a - d
def E0 (D a b d : Pol Lt) : Pol Lt := V .v * A D a d + V .u * S a b - V .g * b + t * d
def NN (D a b d : Pol Lt) : Pol Lt := E0 D a b d + V .mu * a + (N1 - V .rr) * b - V .mu * d
/-- The first linear function. -/
def F1 (D a b d : Pol Lt) : Pol Lt :=
  V .u * (V .rp - V .g) * (V .xn * A D a d - V .xd * S a b) - V .g * V .xd * NN D a b d
/-- The second linear function. -/
def F2 (D a b d : Pol Lt) : Pol Lt :=
  (V .rp - V .g) * (V .mu * D - V .rr * a + V .rr * b + (V .mu - N1) * d - E0 D a b d) - V .g * NN D a b d

def O : Pol Lt := .num 0
/-- The values at the vertices; the last ones are multiplied by `tau`. -/
def F11 : Pol Lt := F1 N1 (V .Q) O O
def F12 : Pol Lt := F1 N1 O (V .Q * V .tau) O
def F14 : Pol Lt := F1 (V .tau) (V .Q * (V .tau - V .P)) O (V .P * V .tau)
def F15 : Pol Lt := F1 N1 O (V .Q * (V .tau - V .P)) (V .P)
def F24 : Pol Lt := F2 (V .tau) (V .Q * (V .tau - V .P)) O (V .P * V .tau)

/-- The multipliers. -/
def mult : ℕ → Pol Lt
  | 2 => V .al * V .de + (N1 - V .g) * V .Q * V .tau * V .h
  | 4 => V .al * V .de
  | 5 => V .al * V .de + V .g * V .Q
  | 6 => (N1 - V .ga * V .c) * V .u * V .u * V .c * V .h
  | 7 => (N1 - V .ga * V .c) * V .u * V .u * V .u * V .rp * V .rp * V .h
  | _ => N1

/-- A certificate: the kind `k` and two weights `W + 1` and `w`. -/
structure Leaf where
  k : ℕ
  W : ℕ
  w : ℕ

/-- The polynomial of a certificate, for a function `F`, the same function `FT` times a positive number, and a positive factor `G`. -/
def Leaf.pol (F FT G : Pol Lt) (q : Leaf) : Pol Lt :=
  match q.k with
  | 0 => F
  | 6 => .num (q.W + 1) * F - .num q.w * G * mult 6 * V .L
  | 7 => .num (q.W + 1) * F - .num q.w * G * mult 7 * V .L
  | 9 => V .ga * (N1 + V .p) * V .c - V .p
  | k => .num (q.W + 1) * FT + .num q.w * mult k * F24

/-- The test for a cover. -/
def check (F FT G : Pol Lt) (T : BoxTree Leaf) : Bool := (T.leaves Box.unit).all fun l => nonneg l.1 (fr den sig (l.2.pol F FT G)).n

/-- The function `S0`, for the value of the second linear function at `i₀ = 0`, and its side conditions `KD ≥ 0`, `mb ≤ 0`. -/
def beB : Pol Lt := V .be * (V .p - V .P + V .Q - V .g * V .o * V .c) + V .Q * V .u * (N1 - V .be)
def J : Pol Lt := V .e * V .p + V .Q
def KD : Pol Lt := (N1 - V .g) * (V .be - V .Q * (N1 - V .be)) * (N1 - V .u * V .Z0) - V .g * V .e * V .de * (N1 - V .be)
def S0 : Pol Lt := beB * (J * (N1 - V .be) - (N1 - V .g) * V .Z0 * V .be) + KD * V .be * (J + V .Z0 * V .v)
def mb : Pol Lt := V .de * V .be - beB

/-- The certificates for the last function. -/
def Leaf.pol0 (q : Leaf) : Pol Lt :=
  match q.k with
  | 0 => .num (q.W + 1) * S0 + .num q.w * mb
  | 1 => V .u * V .Z0 - N1
  | 2 => .num (4 * (q.W + 1)) * S0 - .num (2 * (q.W + 1)) * KD * V .p * V .v
  | 3 => .num (4 * (q.W + 1)) * S0 - .num (2 * (q.W + 1)) * KD * V .p * V .v + .num q.w * V .p * mb
  | _ => .num (4 * (q.W + 1)) * S0 - .num (3 * (q.W + 1)) * KD * V .p * V .v + .num q.w * V .p * mb

/-- The test for this cover. -/
def checkZero (T : BoxTree Leaf) : Bool := (T.leaves Box.unit).all fun l => nonneg l.1 (fr den sig l.2.pol0).n

end MinimalityExtra.NearSideY
