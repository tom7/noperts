module

/-!
# The 49 cubes of solids near the Septopert Classic, in integers

A cube of solids: seven points with the symmetry of the Septopert, whose coordinates are affine functions of three parameters `t` with `|tᵢ| ≤ 1` (`Mem`).
The cubes are `member c` for the `centres` `c`.  There are bounds for the length of a vector (`L3.len`) and for a polynomial (`Q10.low`) on a whole cube.
`V6` is a displacement of the vertices 1 and 4, or a linear form on these displacements.

This file has only definitions and imports nothing.
-/

@[expose] public section

namespace NearSept.Cube

/-- Six integers: a displacement, or a linear form on displacements. -/
structure V6 where
  (a b c d e f : Int)
deriving DecidableEq

def V6.dot (u v : V6) : Int := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d + u.e * v.e + u.f * v.f

def V6.neg (u : V6) : V6 := ⟨-u.a, -u.b, -u.c, -u.d, -u.e, -u.f⟩

/-! ## Polynomials on the cube -/

/-- The affine function `p + q t₀ + r t₁ + s t₂`. -/
structure L4 where
  (p q r s : Int)

def L4.sub (u v : L4) : L4 := ⟨u.p - v.p, u.q - v.q, u.r - v.r, u.s - v.s⟩

/-- A vector of affine functions. -/
structure L3 where
  (x y z : L4)

/-- A polynomial of degree 2: `p + q t₀ + r t₁ + s t₂ + qq t₀² + rr t₁² + ss t₂² + qr t₀ t₁ + qs t₀ t₂ + rs t₁ t₂`. -/
structure Q10 where
  (p q r s qq rr ss qr qs rs : Int)

/-- The inner product of two vectors of affine functions. -/
def L3.dot (u v : L3) : Q10 where
  p := u.x.p * v.x.p + u.y.p * v.y.p + u.z.p * v.z.p
  q := u.x.p * v.x.q + u.x.q * v.x.p + (u.y.p * v.y.q + u.y.q * v.y.p) + (u.z.p * v.z.q + u.z.q * v.z.p)
  r := u.x.p * v.x.r + u.x.r * v.x.p + (u.y.p * v.y.r + u.y.r * v.y.p) + (u.z.p * v.z.r + u.z.r * v.z.p)
  s := u.x.p * v.x.s + u.x.s * v.x.p + (u.y.p * v.y.s + u.y.s * v.y.p) + (u.z.p * v.z.s + u.z.s * v.z.p)
  qq := u.x.q * v.x.q + u.y.q * v.y.q + u.z.q * v.z.q
  rr := u.x.r * v.x.r + u.y.r * v.y.r + u.z.r * v.z.r
  ss := u.x.s * v.x.s + u.y.s * v.y.s + u.z.s * v.z.s
  qr := u.x.q * v.x.r + u.x.r * v.x.q + (u.y.q * v.y.r + u.y.r * v.y.q) + (u.z.q * v.z.r + u.z.r * v.z.q)
  qs := u.x.q * v.x.s + u.x.s * v.x.q + (u.y.q * v.y.s + u.y.s * v.y.q) + (u.z.q * v.z.s + u.z.s * v.z.q)
  rs := u.x.r * v.x.s + u.x.s * v.x.r + (u.y.r * v.y.s + u.y.s * v.y.r) + (u.z.r * v.z.s + u.z.s * v.z.r)

/-- A lower bound for the polynomial for `|tᵢ| ≤ 1`, by the size of its coefficients. -/
def Q10.low (u : Q10) : Int :=
  u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs + min u.qq 0 + min u.rr 0 + min u.ss 0
    - u.qr.natAbs - u.qs.natAbs - u.rs.natAbs

/-! ## Lengths -/

/-- Newton's iteration for the square root. -/
def newton : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | k + 1, n, g => let h := (g + n / g) / 2; if h < g then newton k n h else g

/-- About the square root. -/
def root (n : Nat) : Nat := newton 200 n (2 ^ (n.log2 / 2 + 1))

/-- At least the square root. -/
def rootUp (n : Nat) : Nat := let s := root n + 1; if n ≤ s * s then s else n

/-- An upper bound for the length of `(x, y, z)`. -/
def len3 (x y z : Int) : Nat := rootUp (x * x + y * y + z * z).toNat

/-- An upper bound for the length of the vector on the cube. -/
def L3.len (u : L3) : Nat :=
  len3 u.x.p u.y.p u.z.p + len3 u.x.q u.y.q u.z.q + len3 u.x.r u.y.r u.z.r + len3 u.x.s u.y.s u.z.s

/-! ## The solids -/

/-- A cube of solids: the points `(a, b, b)`, `(c, d, d)`, their images under the symmetry, and `(h, h, h)`. -/
structure Mem where
  (a b c d h : L4)

/-- The vertices. -/
def Mem.x (M : Mem) : Fin 7 → L3
  | 0 => ⟨M.a, M.b, M.b⟩
  | 1 => ⟨M.b, M.a, M.b⟩
  | 2 => ⟨M.b, M.b, M.a⟩
  | 3 => ⟨M.c, M.d, M.d⟩
  | 4 => ⟨M.d, M.c, M.d⟩
  | 5 => ⟨M.d, M.d, M.c⟩
  | 6 => ⟨M.h, M.h, M.h⟩

structure I3 where
  (x y z : Int)
deriving DecidableEq

/-- The edge from the vertex `a` to the vertex `b`. -/
def edge (M : Mem) (a b : Fin 7) : L3 :=
  let u := M.x a
  let v := M.x b
  ⟨v.x.sub u.x, v.y.sub u.y, v.z.sub u.z⟩

/-- How a vertex of the picture is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners `a`, `b`. -/
inductive Hold
  | inner (a b d : Fin 7)
  | corner (a b : Fin 7)

/-! ## The family -/

/-- The cube of the family with centre `(x, y, z)` and half side 16. -/
def member (c : I3) : Mem where
  a := ⟨-94063800 + 17512 * c.x, 16 * 17512, 0, 0⟩
  b := ⟨32765100 + 1029 * c.x + 15463 * c.y, 16 * 1029, 16 * 15463, 0⟩
  c := ⟨70396800 + 9724 * c.x - 14470 * c.y + 13044 * c.z, 16 * 9724, -(16 * 14470), 16 * 13044⟩
  d := ⟨4778800 - 5437 * c.x - 7481 * c.y - 14137 * c.z, -(16 * 5437), -(16 * 7481), -(16 * 14137)⟩
  h := ⟨-51420700 - 18421 * c.x - 1495 * c.y + 15230 * c.z, -(16 * 18421), -(16 * 1495), 16 * 15230⟩

/-- The centres of the 49 cubes. -/
def centres : List I3 := [
  ⟨-80, -16, -48⟩, ⟨-80, -16, -16⟩, ⟨-80, 16, -48⟩, ⟨-80, 16, -16⟩, ⟨-48, -16, -48⟩, ⟨-48, -16, -16⟩,
  ⟨-48, -16, 16⟩, ⟨-48, 16, -48⟩, ⟨-48, 16, -16⟩, ⟨-48, 16, 16⟩, ⟨-48, 48, -48⟩, ⟨-48, 48, -16⟩,
  ⟨-16, -16, -80⟩, ⟨-16, -16, -48⟩, ⟨-16, -16, -16⟩, ⟨-16, -16, 16⟩, ⟨-16, -16, 48⟩, ⟨-16, 16, -80⟩,
  ⟨-16, 16, -48⟩, ⟨-16, 16, -16⟩, ⟨-16, 16, 16⟩, ⟨-16, 48, -48⟩, ⟨-16, 48, -16⟩, ⟨-16, 48, 16⟩,
  ⟨-16, 80, -48⟩, ⟨-16, 80, -16⟩, ⟨16, -48, 16⟩, ⟨16, -48, 48⟩, ⟨16, -48, 80⟩, ⟨16, -16, -48⟩,
  ⟨16, -16, -16⟩, ⟨16, -16, 16⟩, ⟨16, -16, 48⟩, ⟨16, -16, 80⟩, ⟨16, 16, -48⟩, ⟨16, 16, -16⟩,
  ⟨16, 16, 16⟩, ⟨16, 16, 48⟩, ⟨16, 48, -16⟩, ⟨16, 48, 16⟩, ⟨48, -48, 16⟩, ⟨48, -48, 48⟩,
  ⟨48, -48, 80⟩, ⟨48, -16, 16⟩, ⟨48, -16, 48⟩, ⟨48, -16, 80⟩, ⟨48, 16, 16⟩, ⟨48, 16, 48⟩,
  ⟨80, -48, 80⟩]

end NearSept.Cube
