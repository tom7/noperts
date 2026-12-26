module

/-!
# Solids near the Septopert Classic, in integers
The members of the family of the Septopert are seven points whose coordinates are affine functions of three parameters
(`MinimalityExtra.septopertFamilyMember`). A `Box` is a box in the space of the parameters. `Box.family` are its solids, with parameters `t` that go
from -1 to 1. The 49 cubes of `MinimalityExtra.septopertFamilyCubes` are `familyCube c`, for the `cubeCenters` `c`.

For a whole box, there are bounds for the length of a vector (`AffineVec.lenBound`) and for a polynomial (`Quadratic.lowerBound`).
`Int6` is a displacement of the vertices 1 and 4, or a linear form on these displacements.

This file has only definitions and imports nothing. The proofs are in `FamilyCubeBounds.lean`.
-/

@[expose] public section

namespace NearSept.Cube

/-- Six integers: a displacement, or a linear form on displacements. -/
structure Int6 where
  (a b c d e f : Int)
deriving DecidableEq

/-- The value of the linear form `u` at `v`. -/
def Int6.dot (u v : Int6) : Int := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d + u.e * v.e + u.f * v.f

/-- The opposite vector. -/
def Int6.neg (u : Int6) : Int6 := ⟨-u.a, -u.b, -u.c, -u.d, -u.e, -u.f⟩

/-! ## Polynomials in the parameters -/

/-- The affine function `p + q t₀ + r t₁ + s t₂`. -/
structure AffineFn where
  (p q r s : Int)

/-- The difference of two affine functions. -/
def AffineFn.sub (u v : AffineFn) : AffineFn := ⟨u.p - v.p, u.q - v.q, u.r - v.r, u.s - v.s⟩

/-- A vector of affine functions. -/
structure AffineVec where
  (x y z : AffineFn)

/-- A polynomial of degree 2: `p + q t₀ + r t₁ + s t₂ + qq t₀² + rr t₁² + ss t₂² + qr t₀ t₁ + qs t₀ t₂ + rs t₁ t₂`. -/
structure Quadratic where
  (p q r s qq rr ss qr qs rs : Int)

/-- The inner product of two vectors of affine functions. -/
def AffineVec.dot (u v : AffineVec) : Quadratic where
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
def Quadratic.lowerBound (u : Quadratic) : Int :=
  u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs + min u.qq 0 + min u.rr 0 + min u.ss 0
    - u.qr.natAbs - u.qs.natAbs - u.rs.natAbs

/-! ## Lengths -/

/-- `letNat n k = k n`. But the kernel computes the number `n` first, and not again at every place where `k` uses it. -/
def letNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | .succ n => k (.succ n)

theorem letNat_eq {α : Type} (n : Nat) (k : Nat → α) : letNat n k = k n := by cases n <;> rfl

/-- A number whose square is at least `n`: three steps of Newton's method. The result is less than 1.001 times the root, plus 2. -/
def sqrtUp (n : Nat) : Nat :=
  let next (g : Nat) : Nat := ((g.add (n.div g)).div 2).add 1
  letNat (next (Nat.pow 2 ((n.log2.div 2).add 1))) fun g => letNat (next g) next

/-- An upper bound for the length of `(x, y, z)`. -/
def intLenBound (x y z : Int) : Nat := sqrtUp (x * x + y * y + z * z).toNat

/-- An upper bound for the length of the vector for `|tᵢ| ≤ 1`. -/
def AffineVec.lenBound (u : AffineVec) : Nat :=
  intLenBound u.x.p u.y.p u.z.p + intLenBound u.x.q u.y.q u.z.q + intLenBound u.x.r u.y.r u.z.r + intLenBound u.x.s u.y.s u.z.s

/-! ## The solids -/

/-- A family of solids with three parameters: the points `(a, b, b)`, `(c, d, d)`, their images under the symmetry, and `(h, h, h)`. -/
structure SolidFamily where
  (a b c d h : AffineFn)

/-- The seven vertices. -/
def SolidFamily.vertex (M : SolidFamily) : Fin 7 → AffineVec
  | 0 => ⟨M.a, M.b, M.b⟩
  | 1 => ⟨M.b, M.a, M.b⟩
  | 2 => ⟨M.b, M.b, M.a⟩
  | 3 => ⟨M.c, M.d, M.d⟩
  | 4 => ⟨M.d, M.c, M.d⟩
  | 5 => ⟨M.d, M.d, M.c⟩
  | 6 => ⟨M.h, M.h, M.h⟩

/-- Three integers: parameters of a solid. -/
structure Int3 where
  (x y z : Int)
deriving DecidableEq

/-- The edge from the vertex `a` to the vertex `b`. -/
def edge (M : SolidFamily) (a b : Fin 7) : AffineVec :=
  let u := M.vertex a
  let v := M.vertex b
  ⟨v.x.sub u.x, v.y.sub u.y, v.z.sub u.z⟩

/-- How a vertex of the picture is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners `a`, `b`. -/
inductive Hold
  | inner (a b d : Fin 7)
  | corner (a b : Fin 7)

/-! ## The family -/

/-- The coordinates. -/
def Int3.coord (c : Int3) : Fin 3 → Int
  | 0 => c.x
  | 1 => c.y
  | 2 => c.z

/-- The box `center - radius ≤ p ≤ center + radius` in the space of the parameters. -/
structure Box where
  (center radius : Int3)

/-- The solids `MinimalityExtra.septopertFamilyMember p` for `p = center + radius t`. -/
def Box.family (b : Box) : SolidFamily where
  a := ⟨-94063800 + 17512 * b.center.x, 17512 * b.radius.x, 0, 0⟩
  b := ⟨32765100 + 1029 * b.center.x + 15463 * b.center.y, 1029 * b.radius.x, 15463 * b.radius.y, 0⟩
  c := ⟨70396800 + 9724 * b.center.x - 14470 * b.center.y + 13044 * b.center.z, 9724 * b.radius.x, -(14470 * b.radius.y), 13044 * b.radius.z⟩
  d := ⟨4778800 - 5437 * b.center.x - 7481 * b.center.y - 14137 * b.center.z, -(5437 * b.radius.x), -(7481 * b.radius.y), -(14137 * b.radius.z)⟩
  h := ⟨-51420700 - 18421 * b.center.x - 1495 * b.center.y + 15230 * b.center.z, -(18421 * b.radius.x), -(1495 * b.radius.y), 15230 * b.radius.z⟩

/-- The solids of the cube with the center `c` and the side 32. -/
def familyCube (c : Int3) : SolidFamily := Box.family ⟨c, ⟨16, 16, 16⟩⟩

/-- The centers of the 49 cubes, `MinimalityExtra.septopertFamilyCubes`. -/
def cubeCenters : List Int3 := [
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
