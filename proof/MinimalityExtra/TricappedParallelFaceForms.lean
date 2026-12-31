module

public import MinimalityExtra.TricappedOneCloseFacePolynomial

/-!
# The two polynomials of the case with one parallel outer face

The elimination for a tetrahedron with three caps, one outer face of which is parallel to a hub edge, needs the sign of two polynomials in the
positive orthant: `endBody`, at the two ends of the range `q ≤ x ≤ 1`, and `mainBody`, for `x ≤ q`. Their expanded forms have many
monomials and are not written out. Each is evaluated by the kernel in nested coefficient lists (`Minimality.OneClose.Positive.Coeffs`), where
all coefficients are checked to be nonnegative.

This file has the definitions and the check of the coefficients of `mainForm` for the powers `0`, `1`, `2` of the last letter. The other
powers are checked in the next file, which keeps the memory for each of the two files below 4 GB.
-/

@[expose] public section

namespace Minimality.ParallelFace

open Minimality.OneClose.Positive Minimality.OneClose.Positive.Coeffs

section Forms

variable {α : Type} [Add α] [Sub α] [Mul α]

/-- The polynomial of the two ends, homogenized by `a` in the gaps and by `R` in `r`. -/
def endBody (a R u t q p s r c x : α) : α :=
  let k := p + q
  let L2 := q * a - u * p
  let W := a * (a + x) - k * t
  let M := a + x + k
  let P := p * a - x * q
  W * ((s * R - r * x) * L2 * R + p * (r * r * s * s + r * u * (a - t) * R - u * u * R * (R + r))) +
    c * R * (u * p * M - q * P) * a

/-- The polynomial of the range `x ≤ q`, homogenized in the same way. -/
def mainBody (a R u t x q p s r c v : α) : α :=
  let W := (a + x) * (a + x - q) - (p + x) * t
  let P := p * a - x * x
  let N := (a + x) * (a + x)
  let f0 := (s * R - r * x) * W - c * P
  let fm := c * N - W * u * (R + r)
  let fb := r * W * (u * (a - t) * R + s * s * r)
  let l := a + x + (a - q)
  let A2 := s * q * R - x * a * r + (s * q * R - x * a * r)
  let B2 := a * (u * R + t * r + (u * R + t * r) + l * r)
  let C2 := u * l * r
  let den := B2 * (q - u) + C2 * v
  let num := A2 * (q - u) + C2 * p
  a * R * (f0 * den + fm * num) + fb * (p * B2 - v * A2)

/-- The `n`-fold sum. -/
def times (z : α) : Nat → α
  | 0 => z
  | n + 1 => times z n + z

/-- `V⁵ R₀²` taken away from `endBody` at `x = q + z I₀`; `z` is `false` for `x = q` and `true` for `x = a`. -/
def endForm (z : Bool) (V B D0 G0 I0 R0 R1 : α) : α :=
  let u := V + B
  let t := u + D0
  let q := t + G0
  let a := q + I0
  let s := a - u
  let R := R0 + R1
  endBody a R u t q (a - V) s R1 (u * R + s * R1) (cond z a q) - V * V * V * V * V * R0 * R0

/-- The three squares with their factors. -/
def squares (V B D0 Z0 r : α) : α :=
  let a0 := B + D0 + Z0
  let x0 := B + D0
  let y := Z0 - (B + B)
  r * r * r * (a0 * a0 * a0 * a0) * (a0 + x0) * (y * y) +
    r * r * r * V * (Z0 * Z0) * (y * y) * (times (Z0 * Z0) 2 + times (B * Z0) 9 + times (B * B) 7) +
    times (r * r * r * V * D0 * (Z0 * Z0 * Z0) * ((Z0 - B) * (Z0 - B))) 4

/-- The remainder after the squares and `2 V⁷ R₀² R₁`. -/
def mainForm (V B D0 G0 Z0 I0 R0 R1 : α) : α :=
  let u := V + B
  let t := u + D0
  let x := t + G0
  let q := x + Z0
  let a := q + I0
  let s := a - u
  let R := R0 + R1
  mainBody a R u t x q (a - V) s R1 (u * R + s * R1) V - squares V B D0 Z0 R1 -
    times (V * V * V * V * V * V * V * R0 * R0 * R1) 1

end Forms

section Maps

variable {α β : Type} [Add α] [Sub α] [Mul α] [Add β] [Sub β] [Mul β] (e : α → β)
  (ha : ∀ a b, e (a + b) = e a + e b) (hs : ∀ a b, e (a - b) = e a - e b) (hm : ∀ a b, e (a * b) = e a * e b)
include ha hs hm

theorem map_endForm (z : Bool) (V B D0 G0 I0 R0 R1 : α) :
    e (endForm z V B D0 G0 I0 R0 R1) = endForm z (e V) (e B) (e D0) (e G0) (e I0) (e R0) (e R1) := by
  cases z <;> simp only [endForm, endBody, cond, ha, hs, hm]

theorem map_mainForm (V B D0 G0 Z0 I0 R0 R1 : α) :
    e (mainForm V B D0 G0 Z0 I0 R0 R1) = mainForm (e V) (e B) (e D0) (e G0) (e Z0) (e I0) (e R0) (e R1) := by
  simp only [mainForm, mainBody, squares, times, ha, hs, hm]

end Maps

abbrev P6 := Coeffs R5

def pos6 (p : P6) : Bool := p.l.all pos5

/-- `mainForm` with `V = R₀ = 1` in the nested coefficient lists. The outermost letter is `R₁`, then `I₀`, `Z₀`, `G₀`, `D₀`, `B`. -/
def mainL : P6 :=
  mainForm (C (C (C (C (C (C 1)))))) (C (C (C (C (C (X 1)))))) (C (C (C (C (X (C 1)))))) (C (C (C (X (C (C 1))))))
    (C (C (X (C (C (C 1)))))) (C (X (C (C (C (C 1)))))) (C (C (C (C (C (C 1)))))) (X (C (C (C (C (C 1))))))

theorem mainL_low : (mainL.l.take 3).all pos5 = true := by decide +kernel

end Minimality.ParallelFace
