module

/-!
# A checker for the inequalities of two parallel triangles

This file has the definition of a test for boxes with four parameters `z`, `r`, `μ`, `ν`, and the kernel's computation that the test cuts one large box into small boxes that all pass.
`ParallelTrianglesCover.lean` explains the parameters, and it has the proof that the test is correct. All numbers are natural numbers, in the unit `1 / 409600`. Every number in `test` is a bound for a quantity on the
whole box, rounded in the safe direction. This file imports nothing.
-/

@[expose] public section

namespace MinimalityExtra.ParallelTriangles.Cover

-- The kernel recognizes `Nat.add` faster than `+`.
local macro_rules | `($a + $b) => `(Nat.add $a $b)
local macro_rules | `($a - $b) => `(Nat.sub $a $b)
local macro_rules | `($a * $b) => `(Nat.mul $a $b)
local macro_rules | `($a / $b) => `(Nat.div $a $b)

/-- `fN n k = k n`. But the kernel computes the number `n` first, and not again at every place where `k` uses it. -/
def fN (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | .succ n => k (.succ n)

/-- The last part of the test: the two views perpendicular to one edge. `e` is a bound for the difference of the lengths in units of `D`, `d` is a bound for the difference, `y` is a bound for the product. -/
def turnTest (zl zh rl nl Dh RH AH e d y : Nat) : Bool :=
  fN (y * 409600 / RH) fun t =>
  fN ((rl + nl) * 409600 / (409600 + AH - (rl + y))) fun v =>
  Nat.blt v 409600 &&
  fN (409600 - v) fun q =>
  fN (v - (Dh * q / zl + 1)) fun u =>
  fN (409600 * (v + u) + t * (819200 - (v + u))) fun G =>
  Nat.blt (2 * e * zh * (167772160000 - u * u)) (q * G * 409600) && (Nat.blt 0 u || Nat.blt (2 * d * 167772160000) (v * G))

/-- The part of the test that uses the chord. -/
def chordTest (zl zh rl rh ml mh nl nh Dh RL P M AA : Nat) : Bool :=
  Nat.blt (Dh * (rh + 409600 + zh + 2 * mh + nh)) (2 * rl * (409600 + zl + ml - 2 * rl)) &&
  Nat.ble 40960 rl &&
  fN ((409600 + zl + ml - 2 * rl) * (819200 - (3 * rl + 3 * zl + 2 * nl))) fun p =>
  fN ((2 * zl + ml + nl) * (ml + nl)) fun m =>
  Nat.blt m p &&
  fN ((819200 - (4 * rl + 4 * zl + 3 * nl + ml)) * 167772160000 / (p - m) + 1) fun e =>
  fN (Dh * e / 409600 + 1) fun d =>
  fN (2 * AA * d / (409600 + d) + 1) fun l =>
  (Nat.blt (M + 2 * l) P ||
    fN (409600 + zh + mh - 2 * rl) fun RH =>
    fN ((P + zl * RL - (M + rh * RL + 2 * l)) / 2 / RH) fun y =>
    turnTest zl zh rl nl Dh RH (zh + Dh) e d y)

/-- The test for the box `zl ≤ z ≤ zh`, `rl ≤ r ≤ rh`, `ml ≤ μ ≤ mh`, `nl ≤ ν ≤ nh`. -/
def test (zl zh rl rh ml mh nl nh : Nat) : Bool :=
  Nat.blt zh rl || (Nat.blt rh ml || (Nat.blt 409600 (2 * (rl + nl + zl)) ||
  (Nat.ble (2 * rh) 409600 &&
  fN (mh + nh) fun Dh =>
  fN (409600 + zl + ml - 2 * rh) fun RL =>
  fN (2 * ((409600 + ml - rh) * (zl + ml + nl)) + rh * RL) fun P =>
  fN (2 * ((rh + nl) * zl + (409600 - rh) * rh) + zl * RL) fun M =>
  fN ((409600 + mh - rl) * (zh + Dh)) fun AA =>
  fN (409600 + zl + ml - rh + Dh) fun S =>
  (Nat.blt (M * S + 4 * AA * Dh) (P * S) || chordTest zl zh rl rh ml mh nl nh Dh RL P M AA))))

/-- Test the cube with the corner `z, r, m, n` and the side `2 ^ k`. If it fails, halve the four sides, one after the other, and test again. -/
def go : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | .succ k, z, r, m, n =>
    fN (2 ^ k) fun h =>
    fN (z + 2 * h) fun z' => fN (r + 2 * h) fun r' => fN (m + 2 * h) fun m' => fN (n + 2 * h) fun n' =>
    test z z' r r' m m' n n' ||
    let f₃ := fun z z' r r' m => fN (m + h) fun m' => test z z' r r' m m' n n' || (go k z r m n && fN (n + h) fun n => go k z r m n)
    let f₂ := fun z z' r => fN (r + h) fun r' => test z z' r r' m m' n n' || (f₃ z z' r r' m && f₃ z z' r r' (m + h))
    let f₁ := fun z => fN (z + h) fun z' => test z z' r r' m m' n n' || (f₂ z z' r && f₂ z z' (r + h))
    f₁ z && f₁ (z + h)

end MinimalityExtra.ParallelTriangles.Cover
