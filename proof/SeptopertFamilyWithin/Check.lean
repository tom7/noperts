module

public import MinimalityExtra.FamilyCube

/-!
# The program that tests the certificates

The solids are the members of the family of the Septopert whose parameters lie in a box. The claim is that every mirror-odd displacement that moves no vertex
by more than 800 opens every solid of the box, with room for all terms of higher order (`OpensWithin`). `Theorem.lean` explains the idea.

A displacement `y` is given by six numbers. A tree (`ConeTree`) cuts the half space `0 ≤ y₀` along hyperplanes into cones. The program computes the extreme
rays of each cone (`cutCone`). At each leaf of the tree there is a *rule*. It has a view, an outline that says how each vertex is caught in the picture, and a
linear map that gives a rigid motion for each displacement. The map can depend on the parameters of the solid, as an affine function.

After the displacement and the motion, each corner of the shadow must have moved to the inside of its two sides. For each side, this velocity is a linear form
in `y`, whose coefficients are polynomials of degree 3 in the parameters. The terms of higher order are at most `κ |y|₁`, with a number `κ` for each side. Both
are linear on the cone, so it is enough to compare them on its rays (`leafOK`).

## Numbers of many digits

This program is for `decide +kernel`. The kernel computes with natural numbers of any size at almost the same cost, but every step of a program costs some
microseconds. So the program puts many numbers into one:

* A polynomial is one number: its Bernstein coefficients are the digits in the base `2 ^ 176`. Then sums and products of polynomials are sums and products of
  numbers. All sides of the shadow together are one number in the base `2 ^ 11264`. If the Bernstein coefficients are nonnegative, so is the polynomial on the
  box. One operation on binary digits tests this for all of them.
* A ray is one number: its coordinates are the digits in the base `2 ^ 192`.
* For each ray, a number says with its binary digits which walls of the cone do not contain the ray. These numbers for all rays are again one number.

Signed numbers are differences of two natural numbers (`SignedNat`). Functions with a last argument `k` compute something and give it to `k`: so the kernel
computes it only once (`letNat`).

This file has only definitions. The proof that the test is correct is in `Sound.lean`.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-! ## Cones

A cone is given by its *walls*: linear forms that are nonnegative on it. The program has only the number `d` of the walls and the extreme rays. -/

/-- An extreme ray of a cone.
* `num`: its digits in the base `2 ^ 192`, with `2 ^ 60` subtracted, are the six coordinates and minus their sum.
* `size`: a bound for the sum of the absolute values of the coordinates.
* `nonzero`: its binary digits say which walls are not zero on the ray. The last wall has the lowest digit. -/
structure Ray where
  (num size nonzero : Nat)

/-- A ray, the absolute value of a linear form on it, and the binary digit that belongs to the ray in the numbers of a `WallTable`. -/
structure SignedRay where
  (ray : Ray) (value place : Nat)

/-- For all rays of a cone with `d` walls, in the base `2 ^ (d + 1)`: `nonzero` has the digits `Ray.nonzero`, `ones` has the digits 1, and `tops` has the digits
`2 ^ d`. All of them are below `2 ^ width`. -/
structure WallTable where
  (nonzero ones tops width : Nat)

/-- Sort the rays by the sign of a linear form: positive in `P`, negative in `N`, zero in `Z`. The digits of `a` are the coefficients of the form, with `2 ^ 15`
added, in reverse order. So the middle digit of the product with a ray is the value of the form plus `y`. The table has the numbers `m` and `o` so far, and `t`
is the position of the next digit. -/
def sortRays (a y d : Nat) : List Ray → Nat → Nat → Nat → List SignedRay → List SignedRay → List SignedRay →
    (WallTable → List SignedRay → List SignedRay → List SignedRay → Bool) → Bool
  | [], t, m, o, P, N, Z, k => k ⟨m, o, o.shiftLeft d, t⟩ P N Z
  | r :: R, t, m, o, P, N, Z, k =>
    letNat (((r.num.mul a).shiftRight 1152).mod (2 ^ 192)) fun X => letNat (t.add d) fun e => letNat (e.add 1) fun q =>
    match X.sub y with
    | .succ x => sortRays a y d R q (m.add (r.nonzero.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) (⟨r, .succ x, e⟩ :: P) N Z k
    | 0 => match y.sub X with
      | .succ x => sortRays a y d R q (m.add (r.nonzero.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) P (⟨r, .succ x, e⟩ :: N) Z k
      | 0 => sortRays a y d R q (m.add (r.nonzero.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) P N (⟨r, 0, e⟩ :: Z) k

/-- For the rays of a list: the numbers with the digits `Ray.nonzero`, `2 ^ place` and 1. -/
structure RayDigits where
  (nonzero places ones : Nat)

/-- Add the digits for a list. The base is `2 ^ b`, and `t` is the position of the next digit. -/
def addRayDigits (b : Nat) : List SignedRay → Nat → RayDigits → (Nat → RayDigits → Bool) → Bool
  | [], t, S, k => k t S
  | i :: L, t, S, k => letNat (t.add b) fun q =>
    addRayDigits b L q ⟨S.nonzero.add (i.ray.nonzero.shiftLeft t), S.places.add (Nat.shiftLeft 1 (i.place.add t)), S.ones.add (Nat.shiftLeft 1 t)⟩ k

/-- Which rays lie in a face, for many faces at once. The number `u` has a digit `v < 2 ^ d` in the base `2 ^ (width + 1)` for each face: its binary digits say
which walls do not contain the face. The number `o` has the digits 1. The result has for each face the sum of the numbers `2 ^ place` of all rays in the
face. -/
def WallTable.raysInFace (D : WallTable) (o u : Nat) : Nat :=
  Nat.land ((D.tops.mul o).sub ((Nat.lor (D.nonzero.mul o) (u.mul D.ones)).sub (u.mul D.ones))) (D.tops.mul o)

/-- No ray lies in the smallest face of another one. -/
def noRayInFace (D : WallTable) (S : RayDigits) : Bool := (D.raysInFace S.ones S.nonzero).beq S.places

/-- `2 ^ 60` in the seven digits of a ray: all coordinates are 0. -/
def offset : Nat := 2 ^ 60 * ((2 ^ 1344 - 1) / (2 ^ 192 - 1))

/-- `2 ^ 62 - 1` in the seven digits of a ray. -/
def maxNum : Nat := (2 ^ 62 - 1) * ((2 ^ 1344 - 1) / (2 ^ 192 - 1))

/-- The greatest common divisor of `g` and the numbers `d - o`, for the first digits `d` of `p`. The first argument says how many. -/
def content (o : Nat) : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | .succ n, p, g => letNat (p.mod (2 ^ 192)) fun d => letNat (p.shiftRight 192) fun p => content o n p (g.gcd ((d.sub o).add (o.sub d)))

/-- The ray in the direction `y i + x j`, divided by the greatest common divisor of its coordinates. It is tested that the division is exact. The binary digits
of `n` say which walls are not zero on `i` or on `j`. -/
def newRay (x y : Nat) (i j : Ray) (n : Nat) (k : Ray → Bool) : Bool :=
  letNat ((y.mul i.num).add (x.mul j.num)) fun q => letNat (content ((x.add y).mul (2 ^ 60)) 6 q 0) fun g =>
  letNat ((q.add (g.mul offset)).sub ((x.add y).mul offset) |>.div g) fun p =>
  letNat ((y.mul i.size).add (x.mul j.size)) fun s =>
  ((g.mul p).add ((x.add y).mul offset)).beq (q.add (g.mul offset)) && (p.lor maxNum).beq maxNum &&
    Nat.ble s (2 ^ 180) && Nat.ble 1 g && Nat.ble g (2 ^ 120) &&
  letNat (s.div g) fun s => letNat (n.mul 2) fun n => k ⟨p, s, n⟩

/-- Put the new rays between `i` and some rays of `L` in front of `A`. They are those for which the digit of `W` in the base `2 ^ b`, from the position `t`
on, is not 0. Here `x` is a large power of 2, and `c = 2 ^ b - 1`. (`v` is the number of the digits 0 at the position `t`. A wrong `v` would not be
accepted.) The first list bounds the number of steps. -/
def newRaysFrom (i : SignedRay) (W b c x : Nat) : List SignedRay → List SignedRay → Nat → List Ray → (List Ray → Bool) → Bool
  | [], _, t, A, k => (W.shiftRight t).beq 0 && k A
  | _ :: F, L, t, A, k => match (W.shiftRight t).beq 0 with
    | true => k A
    | false =>
      letNat (((((((W.shiftRight t).gcd x).mul 2).shiftRight b).sub 1).div c).mod c) fun v => letNat (b.mul v) fun q =>
      ((W.shiftRight t).mod (Nat.shiftLeft 1 q)).beq 0 &&
      match L.drop v with
      | [] => false
      | ⟨r, y, _⟩ :: L => letNat ((t.add q).add b) fun t =>
        newRay i.value y i.ray r (Nat.lor i.ray.nonzero r.nonzero) fun r => newRaysFrom i W b c x F L t (r :: A) k

/-- Put the new rays in front of `A`: one for each pair in `P` and `N` such that no third ray lies in the smallest face of both. `S` has the digits for `N`. -/
def newRays (D : WallTable) (N : List SignedRay) (S : RayDigits) (b c x : Nat) : List SignedRay → List Ray → (List Ray → Bool) → Bool
  | [], A, k => k A
  | i :: P, A, k =>
    newRaysFrom i (Nat.land ((S.ones.shiftLeft D.width).sub
        (Nat.xor (D.raysInFace S.ones (Nat.lor S.nonzero (i.ray.nonzero.mul S.ones))) ((S.ones.shiftLeft i.place).add S.places))) (S.ones.shiftLeft D.width))
      b c x N N 0 A fun A => newRays D N S b c x P A k

/-- Put the old rays of a list in front of `A`, with a binary digit for the new wall: `t = 0` if it is zero on them, and 1 if not. -/
def addWall (t : Nat) : List SignedRay → List Ray → (List Ray → Bool) → Bool
  | [], A, k => k A
  | ⟨⟨p, s, n⟩, _, _⟩ :: L, A, k => letNat ((n.mul 2).add t) fun n => addWall t L (⟨p, s, n⟩ :: A) k

/-- Decode a linear form. The digits of `D` in the base `2 ^ 16`, with `2 ^ 15` subtracted, are its six coefficients. The results are the arguments `a` and `y`
of `sortRays`. -/
def decodeForm (D : Nat) (k : Nat → Nat → Bool) : Bool :=
  letNat (D.mod 65536) fun a => letNat ((D.shiftRight 16).mod 65536) fun b => letNat ((D.shiftRight 32).mod 65536) fun c =>
  letNat ((D.shiftRight 48).mod 65536) fun d => letNat ((D.shiftRight 64).mod 65536) fun e => letNat ((D.shiftRight 80).mod 65536) fun f =>
  letNat ((((((a.shiftLeft 1152).add (b.shiftLeft 960)).add (c.shiftLeft 768)).add (d.shiftLeft 576)).add (e.shiftLeft 384)).add (f.shiftLeft 192)
    |>.add 32768) fun α =>
  letNat ((((((a.add b).add c).add d).add e).add f |>.add 32768).mul (2 ^ 60)) fun y => k α y

/-- Cut the cone with `d` walls and the rays `R` at the hyperplane of the form `D`. The test is `s` for the part where the form is `≤ 0`, and `t` for the
other part. -/
def cutCone (D d : Nat) (R : List Ray) (s t : List Ray → Bool) : Bool :=
  decodeForm D fun a y => sortRays a y d R 0 0 0 [] [] [] fun D P N Z =>
    letNat (D.width.add 1) fun b =>
    addRayDigits b N 0 ⟨0, 0, 0⟩ fun q S => addRayDigits b P q S fun q' S' => addRayDigits b Z q' S' fun _ S' =>
    noRayInFace D S' && newRays D N S b ((Nat.shiftLeft 1 b).sub 1) (Nat.shiftLeft 1 q) P [] fun A =>
      (addWall 1 N A fun A => addWall 0 Z A s) && (addWall 1 P A fun A => addWall 0 Z A t)

/-! ## Signed numbers -/

/-- The integer `plus - minus`. -/
structure SignedNat where
  (plus minus : Nat)

namespace SignedNat
/-- The number 0. -/
def zero : SignedNat := ⟨0, 0⟩
/-- The sum. -/
def add (u v : SignedNat) : SignedNat := ⟨u.plus.add v.plus, u.minus.add v.minus⟩
/-- The opposite number. -/
def neg (u : SignedNat) : SignedNat := ⟨u.minus, u.plus⟩
/-- The product. -/
def mul (u v : SignedNat) : SignedNat :=
  ⟨(u.plus.mul v.plus).add (u.minus.mul v.minus), (u.plus.mul v.minus).add (u.minus.mul v.plus)⟩
/-- The product with `2 ^ t`. -/
def shift (v : SignedNat) (t : Nat) : SignedNat := ⟨v.plus.shiftLeft t, v.minus.shiftLeft t⟩
/-- The absolute value. -/
def abs (u : SignedNat) : Nat := letNat u.plus fun p => letNat u.minus fun m => (p.sub m).add (m.sub p)
/-- The square. -/
def sq (u : SignedNat) : Nat := letNat u.abs fun a => a.mul a
/-- An integer as a signed number. -/
def ofInt (n : Int) : SignedNat := ⟨n.toNat, (-n).toNat⟩
end SignedNat

/-- `letSigned u k = k u`, but the two numbers are computed first. -/
def letSigned {α : Type} (u : SignedNat) (k : SignedNat → α) : α := letNat u.plus fun p => letNat u.minus fun m => k ⟨p, m⟩

/-- Three signed numbers. -/
structure SignedVector where
  (x y z : SignedNat)

/-- `letVector u k = k u`, but the numbers are computed first. -/
def letVector {α : Type} (u : SignedVector) (k : SignedVector → α) : α :=
  letSigned u.x fun x => letSigned u.y fun y => letSigned u.z fun z => k ⟨x, y, z⟩

namespace SignedVector
/-- The vector 0. -/
def zero : SignedVector := ⟨.zero, .zero, .zero⟩
/-- The sum. -/
def add (u v : SignedVector) : SignedVector := ⟨u.x.add v.x, u.y.add v.y, u.z.add v.z⟩
/-- The difference. -/
def sub (u v : SignedVector) : SignedVector := ⟨u.x.add v.x.neg, u.y.add v.y.neg, u.z.add v.z.neg⟩
/-- The opposite vector. -/
def neg (u : SignedVector) : SignedVector := ⟨u.x.neg, u.y.neg, u.z.neg⟩
/-- The product with a number. -/
def smul (a : SignedNat) (u : SignedVector) : SignedVector := ⟨a.mul u.x, a.mul u.y, a.mul u.z⟩
/-- The product with `2 ^ t`. -/
def shift (v : SignedVector) (t : Nat) : SignedVector := ⟨v.x.shift t, v.y.shift t, v.z.shift t⟩
/-- The inner product. -/
def dot (u v : SignedVector) : SignedNat := ((u.x.mul v.x).add (u.y.mul v.y)).add (u.z.mul v.z)
/-- The cross product. -/
def cross (u v : SignedVector) : SignedVector :=
  ⟨(u.y.mul v.z).add (u.z.mul v.y).neg, (u.z.mul v.x).add (u.x.mul v.z).neg, (u.x.mul v.y).add (u.y.mul v.x).neg⟩
/-- The sum of the squares. -/
def sq (u : SignedVector) : Nat := (u.x.sq.add u.y.sq).add u.z.sq
end SignedVector

/-! ## Polynomials as numbers

The parameters are `t₀`, `t₁`, `t₂` with `|tᵢ| ≤ 1`. Let `pᵢ = (1 + tᵢ) / 2` and `mᵢ = (1 - tᵢ) / 2`. The polynomial `Σ c p₀ⁱ m₀ⁿ⁻ⁱ p₁ʲ m₁ⁿ⁻ʲ p₂ᵏ m₂ⁿ⁻ᵏ` of
degree `n` is the number `Σ c Bⁱ B⁴ʲ B¹⁶ᵏ` with `B = 2 ^ 176`. So the product of two polynomials is the product of their numbers, as long as the degree is at
most 3. Then a polynomial has 64 digits. The numbers for the sides of the shadow are put together in the base `B⁶⁴ = 2 ^ 11264`. -/

/-- The affine function `const + x t₀ + y t₁ + z t₂` of the parameters. -/
structure Affine where
  (const x y z : SignedNat)

/-- The affine function 0. -/
def Affine.zero : Affine := ⟨.zero, .zero, .zero, .zero⟩

/-- The numbers of the polynomials 1, `t₀`, `t₁` and `t₂`, of degree 1. -/
structure Basis where
  (one x y z : SignedNat)

/-- These numbers. The functions get them as an argument, so that they are computed only once. -/
def basis : Basis where
  one := ⟨(2 ^ 176 + 1) * (2 ^ 704 + 1) * (2 ^ 2816 + 1), 0⟩
  x := ⟨2 ^ 176 * ((2 ^ 704 + 1) * (2 ^ 2816 + 1)), (2 ^ 704 + 1) * (2 ^ 2816 + 1)⟩
  y := ⟨2 ^ 704 * ((2 ^ 176 + 1) * (2 ^ 2816 + 1)), (2 ^ 176 + 1) * (2 ^ 2816 + 1)⟩
  z := ⟨2 ^ 2816 * ((2 ^ 176 + 1) * (2 ^ 704 + 1)), (2 ^ 176 + 1) * (2 ^ 704 + 1)⟩

/-- The number of an affine function. -/
def Affine.num (B : Basis) (u : Affine) : SignedNat :=
  (((u.const.mul B.one).add (u.x.mul B.x)).add (u.y.mul B.y)).add (u.z.mul B.z)

/-- The binary digit `2 ^ 175` in each coefficient of `n` polynomials. A coefficient below `2 ^ 175` is negative if and only if it has this digit. -/
def signBits (n : Nat) : Nat := ((((Nat.pow 2 (Nat.mul 11264 n)).sub 1).div (2 ^ 176 - 1)).mul (2 ^ 175))

/-! ## The vertices -/

/-- The coordinates of a vertex: in the center of the box, and as numbers of polynomials. -/
structure Vertex where
  (center poly : SignedVector)

/-- For all parameters, the vertex `(u, v, v)` is closer to 0 than 140000000, and closer than 2300000 to its place in the center of the box. -/
def vertexOK (u v : AffineFn) : Bool :=
  let r (u : AffineFn) : Nat := (u.q.natAbs.add u.r.natAbs).add u.s.natAbs
  letNat (r u) fun a => letNat (r v) fun b => letNat (u.p.natAbs.add a) fun c => letNat (v.p.natAbs.add b) fun d =>
  Nat.ble ((a.mul a).add ((b.mul b).mul 2)) (2300000 ^ 2) && Nat.ble ((c.mul c).add ((d.mul d).mul 2)) (140000000 ^ 2)

/-- Compute the seven vertices of the solids `M`, and test `vertexOK` for them. -/
def withVertices (B : Basis) (M : SolidFamily) (k : List Vertex → Bool) : Bool :=
  let num (u : AffineFn) (k : SignedNat → SignedNat → Bool) : Bool :=
    letSigned (.ofInt u.p) fun c => letSigned (Affine.num B ⟨c, .ofInt u.q, .ofInt u.r, .ofInt u.s⟩) fun p => k c p
  vertexOK M.a M.b && vertexOK M.c M.d && vertexOK M.h M.h &&
  num M.a fun a a' => num M.b fun b b' => num M.c fun c c' => num M.d fun d d' => num M.h fun h h' =>
  k [⟨⟨a, b, b⟩, ⟨a', b', b'⟩⟩, ⟨⟨b, a, b⟩, ⟨b', a', b'⟩⟩, ⟨⟨b, b, a⟩, ⟨b', b', a'⟩⟩, ⟨⟨c, d, d⟩, ⟨c', d', d'⟩⟩, ⟨⟨d, c, d⟩, ⟨d', c', d'⟩⟩,
    ⟨⟨d, d, c⟩, ⟨d', d', c'⟩⟩, ⟨⟨h, h, h⟩, ⟨h', h', h'⟩⟩]

/-- The vertex with the number `i`. -/
def vertexAt (V : List Vertex) (i : Nat) : Vertex := V.getD i ⟨.zero, .zero⟩

/-! ## Outlines -/

/-- How a vertex is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners `a`, `b`. This is `Cube.Hold` with natural
numbers. A list of seven of them is an *outline*. -/
inductive HoldCode
  | inner (a b d : Nat)
  | corner (a b : Nat)

/-- A vertex `point`, and the side from the vertex `start` to `stop`. -/
structure Side where
  (point start stop : Nat)

/-- For the vertices `c`, `c + 1`, .., the triangles that must have the right orientation: `point` lies to the left of the side. -/
def triangles : List HoldCode → Nat → List Side
  | [], _ => []
  | .inner a b d :: H, c => ⟨d, a, b⟩ :: ⟨c, a, b⟩ :: ⟨c, b, d⟩ :: ⟨c, d, a⟩ :: triangles H (.succ c)
  | .corner a b :: H, c => ⟨b, c, a⟩ :: triangles H (.succ c)

/-- For those of the vertices `c`, `c + 1`, .. that are corners, the two sides at the corner. The corner has to move to the inside of them. -/
def cornerSides : List HoldCode → Nat → List Side
  | [], _ => []
  | .inner .. :: H, c => cornerSides H (.succ c)
  | .corner a b :: H, c => ⟨c, c, a⟩ :: ⟨c, b, c⟩ :: cornerSides H (.succ c)

/-- The numbers of the vertices are less than 7. -/
def HoldCode.ok : HoldCode → Bool
  | .inner a b d => a.blt 7 && b.blt 7 && d.blt 7
  | .corner a b => a.blt 7 && b.blt 7

/-- The outline catches seven vertices. -/
def outlineOK (C : List HoldCode) : Bool := C.length.beq 7 && C.all HoldCode.ok

/-! ## Rules: the map from displacements to motions

The map is a list of six motions, one for each coordinate of the displacement. There is a number `N = 2 ^ (27 + a)`: angular velocities are in units of `1 / N`,
and velocities in units of `2 ^ 27 / N`. -/

/-- A motion that depends on the parameters: the angular velocity `(x, y, z)` and the velocity `(u, v, w)`. -/
structure Motion where
  (x y z u v w : Affine)

/-- Decode an affine function: a constant of `b` binary digits, and three coefficients of `d` binary digits in units of `2 ^ g`. The rest of the number is the
second argument of `k`. -/
def decodeAffine (b d g D : Nat) (k : Affine → Nat → Bool) : Bool :=
  let co (D : Nat) : SignedNat := ⟨(D.mod (Nat.pow 2 d)).shiftLeft g, Nat.shiftLeft 1 ((d.sub 1).add g)⟩
  letSigned ⟨D.mod (Nat.pow 2 b), Nat.pow 2 (b.sub 1)⟩ fun c => letNat (D.shiftRight b) fun D =>
  letSigned (co D) fun x => letNat (D.shiftRight d) fun D => letSigned (co D) fun y => letNat (D.shiftRight d) fun D =>
  letSigned (co D) fun z => letNat (D.shiftRight d) fun D => k ⟨c, x, y, z⟩ D

/-- Decode a motion. The coordinate `j` of the velocity is 0, because the velocity in the direction of the view does not matter. -/
def decodeMotion (j b d g D : Nat) (k : Motion → Nat → Bool) : Bool :=
  decodeAffine b d g D fun x D => decodeAffine b d g D fun y D => decodeAffine b d g D fun z D =>
  decodeAffine b d g D fun u D => decodeAffine b d g D fun v D =>
  match j with
  | 0 => k ⟨x, y, z, .zero, u, v⟩ D
  | 1 => k ⟨x, y, z, u, .zero, v⟩ D
  | _ => k ⟨x, y, z, u, v, .zero⟩ D

/-- Decode a list of motions. The first number is its length. -/
def decodeMotions (j b d g : Nat) : Nat → Nat → (List Motion → Bool) → Bool
  | 0, _, k => k []
  | .succ n, D, k => decodeMotion j b d g D fun m D => decodeMotions j b d g n D fun L => k (m :: L)

/-! ## Rules: the speed of the vertices -/

/-- Sums of squares of the coefficients of a map: for the angular velocities in the center of the box, for the coefficients of the parameters in the angular
velocities, and for those in the velocities. -/
structure MapSquares where
  (rotation rotationSlope velocitySlope : Nat)

/-- The sum of the squares of the coefficients of the parameters. -/
def Affine.slopeSq (u : Affine) : Nat := (u.x.sq.add u.y.sq).add u.z.sq

/-- Compute these sums. -/
def mapSquares : List Motion → MapSquares
  | [] => ⟨0, 0, 0⟩
  | m :: L => match mapSquares L with
    | ⟨o, o', u'⟩ => ⟨((o.add m.x.const.sq).add m.y.const.sq).add m.z.const.sq, ((o'.add m.x.slopeSq).add m.y.slopeSq).add m.z.slopeSq,
        ((u'.add m.u.slopeSq).add m.v.slopeSq).add m.w.slopeSq⟩

/-- A motion in the center of the box: the angular velocity, its inner product with the view, and the cross product of the view and the velocity. -/
structure CenterMotion where
  (rotation : SignedVector) (viewDot : SignedNat) (turnedVelocity : SignedVector)

/-- The motions in the center of the box, for the view `w`; `s` is `2 ^ 27`. -/
def centerMotions (w : SignedVector) (s : SignedNat) : List Motion → (List CenterMotion → Bool) → Bool
  | [], k => k []
  | m :: L, k => letVector ⟨m.x.const, m.y.const, m.z.const⟩ fun o => letSigned (w.dot o) fun g =>
    letVector (w.cross (.smul s ⟨m.u.const, m.v.const, m.w.const⟩)) fun t => centerMotions w s L fun L => k (⟨o, g, t⟩ :: L)

/-- How the vertex `c` moves if the coordinate `q` of the displacement is 1, for a linear image of the space: `x`, `y` and `z` are the images of the unit
vectors. The displacements of the vertices 2 and 5 are minus the mirror images of those of 1 and 4. -/
def unitDisplacement (x y z : SignedVector) (c q : Nat) : SignedVector :=
  match c, q with
  | 1, 0 => x
  | 1, 1 => y
  | 1, 2 => z
  | 2, 0 => x.neg
  | 2, 1 => z.neg
  | 2, 2 => y.neg
  | 4, 3 => x
  | 4, 4 => y
  | 4, 5 => z
  | 5, 3 => x.neg
  | 5, 4 => z.neg
  | 5, 5 => y.neg
  | _, _ => .zero

/-- The sum over the coordinates `q`, `q + 1`, .. of the square of `N` times the velocity of the vertex `c`, in the picture. The vertex is `K`, its product with
the view is `h`, and `x`, `y`, `z` are `N` times the cross products of the view and the unit vectors. -/
def speedSq (x y z K : SignedVector) (h : SignedNat) (c : Nat) : List CenterMotion → Nat → Nat
  | [], _ => 0
  | m :: L, q =>
    letVector (((SignedVector.smul h m.rotation).add (.smul m.viewDot.neg K)).add (m.turnedVelocity.add (unitDisplacement x y z c q))) fun u =>
    letNat u.sq fun n => n.add (speedSq x y z K h c L (.succ q))

/-- For each vertex, a bound for `N` times its speed in the picture; `d` is a bound for the change of the velocities in the box. -/
def speeds (w x y z : SignedVector) (d : Nat) (L : List CenterMotion) : List Vertex → Nat → (List Nat → Bool) → Bool
  | [], _, k => k []
  | v :: V, c, k => letSigned (w.dot v.center) fun h => letNat (sqrtUp (speedSq x y z v.center h c L 0) |>.add d) fun n =>
    speeds w x y z d L V (.succ c) fun S => k (n :: S)

/-- The largest number of a list. -/
def largest : List Nat → Nat
  | [] => 0
  | n :: L => letNat (largest L) fun k => match n.ble k with
    | true => k
    | false => n

/-! ## Rules: the sides of the shadow -/

/-- The triangles have the right orientation, with room for motions: twice the area, times the length of the view, is at least the constant polynomial `l`. The
number `h` is `signBits 1`. -/
def trianglesOK (w : SignedVector) (V : List Vertex) (l h : Nat) : List Side → Bool
  | [] => true
  | t :: L => letVector (SignedVector.sub (vertexAt V t.stop).poly (vertexAt V t.start).poly) fun e => letVector (w.cross e) fun n =>
    letSigned (n.dot (SignedVector.sub (vertexAt V t.point).poly (vertexAt V t.start).poly)) fun d =>
    Nat.ble (d.minus.add l) d.plus && (Nat.land (d.plus.sub (d.minus.add l)) h).beq 0 && trianglesOK w V l h L

/-- What a rule needs for its corner sides. Each number has a digit in the base `2 ^ 11264` for each side, and all are below `2 ^ width`. The velocity to the
inside of a side is linear in the displacement, the angular velocity and the velocity.
* `a` to `f`: the factors of the six coordinates of the displacement.
* `moment`, `normal`: the factors of the angular velocity and of the velocity.
* `bounds`: the bounds `κ` for the terms of higher order, times the polynomial 1. -/
structure SideNumbers where
  (a b c d e f : SignedNat) (moment normal : SignedVector) (bounds width : Nat)

/-- Add the factors of the displacement for one more side, whose normal vector is `n` and whose point is the vertex `c`. -/
def addDisplacement (n : SignedVector) (S : SideNumbers) (c : Nat)
    (k : SignedNat → SignedNat → SignedNat → SignedNat → SignedNat → SignedNat → Bool) : Bool :=
  let A (x y z : SignedNat) : Bool := letSigned (S.a.add (x.shift S.width)) fun a => letSigned (S.b.add (y.shift S.width)) fun b =>
    letSigned (S.c.add (z.shift S.width)) fun c => k a b c S.d S.e S.f
  let B (x y z : SignedNat) : Bool := letSigned (S.d.add (x.shift S.width)) fun d => letSigned (S.e.add (y.shift S.width)) fun e =>
    letSigned (S.f.add (z.shift S.width)) fun f => k S.a S.b S.c d e f
  match c with
  | 1 => A n.x n.y n.z
  | 2 => A n.x.neg n.z.neg n.y.neg
  | 4 => B n.x n.y n.z
  | 5 => B n.x.neg n.z.neg n.y.neg
  | _ => k S.a S.b S.c S.d S.e S.f

/-- Compute the numbers for a list of sides. As polynomials, `f` is `N` of degree 2, `s` is `2 ^ 27` of degree 1, and `u` is 1 of degree 3. The bound for the
terms of higher order at a side is `x` times its length in the center of the box, plus `y` times the speed of the point (from the list `S`), plus `z`. -/
def sideNumbers (w : SignedVector) (V : List Vertex) (f s : SignedNat) (u x y z : Nat) (S : List Nat) : List Side → (SideNumbers → Bool) → Bool
  | [], k => k ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, 0, 0⟩
  | t :: L, k => sideNumbers w V f s u x y z S L fun R =>
    letNat (((x.mul (sqrtUp (w.cross (SignedVector.sub (vertexAt V t.stop).center (vertexAt V t.start).center)).sq)).add
      (y.mul (S.getD t.point 0))).add z) fun κ => Nat.ble κ (2 ^ 80) &&
    letVector (SignedVector.sub (vertexAt V t.stop).poly (vertexAt V t.start).poly) fun e => letVector (w.cross e) fun n =>
    letVector (R.moment.add (((vertexAt V t.point).poly.cross n).shift R.width)) fun r =>
    letVector (R.normal.add ((SignedVector.smul s n).shift R.width)) fun m => letNat (R.bounds.add ((κ.mul u).shiftLeft R.width)) fun κ =>
    letVector (SignedVector.smul f n) fun n => addDisplacement n R t.point fun a b c d e f =>
    letNat (R.width.add 11264) fun t => k ⟨a, b, c, d, e, f, r, m, κ, t⟩

/-- What the leaves need to know of a rule.
* `signs`: `signBits` for all corner sides.
* `bounds`: the bounds `κ` for the terms of higher order, times the polynomial 1.
* `shift`: a large number, so that the other numbers are nonnegative.
* `a` to `f`: for each coordinate of the displacement, the velocities to the inside of all sides, plus `shift`.
* `total`: `2 ^ 60` times the sum of `a` to `f` and `shift`. -/
structure InsideSpeeds where
  (signs bounds shift a b c d e f total : Nat)

/-- The velocities to the inside of all sides for one coordinate of the displacement, with the factor `d` of the coordinate and its motion `m`. -/
def insideSpeed (B : Basis) (g : Nat) (S : SideNumbers) (d : SignedNat) (m : Motion) (k : Nat → Bool) : Bool :=
  letVector ⟨m.x.num B, m.y.num B, m.z.num B⟩ fun x => letVector ⟨m.u.num B, m.v.num B, m.w.num B⟩ fun u =>
  letSigned ((d.add (x.dot S.moment)).add (u.dot S.normal)) fun r => Nat.ble r.minus (r.plus.add g) && letNat ((r.plus.add g).sub r.minus) k

/-- Compute the numbers for a list of six motions. -/
def insideSpeeds (B : Basis) (h : Nat) (S : SideNumbers) : List Motion → (InsideSpeeds → Bool) → Bool
  | [m₀, m₁, m₂, m₃, m₄, m₅], k => letNat (h.shiftRight 1) fun g =>
    insideSpeed B g S S.a m₀ fun a => insideSpeed B g S S.b m₁ fun b => insideSpeed B g S S.c m₂ fun c =>
    insideSpeed B g S S.d m₃ fun d => insideSpeed B g S S.e m₄ fun e => insideSpeed B g S S.f m₅ fun f =>
    letNat ((((((((a.add b).add c).add d).add e).add f).add g).mul (2 ^ 60))) fun t => k ⟨h, S.bounds, g, a, b, c, d, e, f, t⟩
  | _, _ => false

/-! ## Rules: the test -/

/-- The test of a rule with the number `D`. From the lowest binary digit on, `D` has the number of the outline in the list `H` (8 digits), the view (three times
15), the number `j` of `decodeMotion` (2), the number `a` with `N = 2 ^ (27 + a)` (4), the numbers `b`, `d` and `g` of `decodeAffine` (4 each), and the map.

For a displacement of length 1, `N` times the angular velocity is at most `o`, and `N` times the velocity of the vertex `i` in the picture is at most `Sᵢ`. The
length of the view `w` is between 9950 and 10050. A displacement moves no vertex by more than 800, so its length is at most 2400. Then all vertices move by at
most `s` in the picture. The test compares this with the triangles, and computes the bounds for the terms of higher order from it. -/
def ruleOK (B : Basis) (H : List (List HoldCode)) (V : List Vertex) (D : Nat) (k : InsideSpeeds → Bool) : Bool :=
  letNat (D.shiftRight 71) fun E =>
  let C := H.getD (D.mod 256) []
  let co (i : Nat) : SignedNat := ⟨(D.shiftRight i).mod 32768, 16384⟩
  letVector ⟨co 8, co 23, co 38⟩ fun w =>
  letNat (Nat.pow 2 (((D.shiftRight 55).mod 16).add 27)) fun N => letNat ((D.shiftRight 63).mod 16) fun d => letNat ((D.shiftRight 67).mod 16) fun g =>
  Nat.ble (d.add g) 17 && decodeMotions ((D.shiftRight 53).mod 4) ((D.shiftRight 59).mod 16) d g 6 E fun L =>
  match mapSquares L with
  | ⟨o, o', u'⟩ =>
    letNat (sqrtUp (o'.mul 3)) fun o' => letNat (sqrtUp o) fun o₀ => letNat (o₀.add o') fun o => letNat (sqrtUp (u'.mul 3)) fun u' =>
    letNat ((((o'.mul 140000000).add (o₀.mul 2300000)).add (u'.mul (2 ^ 27))).mul 10050) fun d =>
    letVector (w.cross ⟨⟨N, 0⟩, .zero, .zero⟩) fun x => letVector (w.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) fun y =>
    letVector (w.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) fun z =>
    centerMotions w ⟨2 ^ 27, 0⟩ L fun T => speeds w x y z d T V 0 fun S =>
    letNat ((((largest S).mul 1200).div (N.mul 9950)).add 1608) fun s => letNat (o.mul 803) fun x =>
    outlineOK C && Nat.ble s (2 ^ 30) && Nat.ble (9950 ^ 2) w.sq && Nat.ble w.sq (10050 ^ 2) && Nat.ble (o.mul (2400 * 2048)) N &&
    trianglesOK w V ((((s.mul (s.add 280000000)).mul (4 * 10050)).add 1).mul (B.one.plus.mul B.one.plus)) (signBits 1) (triangles C 0) &&
    sideNumbers w V ⟨N.mul (B.one.plus.mul B.one.plus), 0⟩ ⟨Nat.mul (2 ^ 27) B.one.plus, 0⟩ (B.one.plus.mul (B.one.plus.mul B.one.plus)) x s
      (((x.mul 10050).mul (s.add 4600000)).add 1) S (cornerSides C 0) fun S =>
    insideSpeeds B (signBits (cornerSides C 0).length) S L k

/-- Test a list of rules. -/
def rulesOK (B : Basis) (H : List (List HoldCode)) (V : List Vertex) : List Nat → (List InsideSpeeds → Bool) → Bool
  | [], k => k []
  | D :: L, k => ruleOK B H V D fun R => rulesOK B H V L fun L => k (R :: L)

/-! ## Leaves -/

/-- The digit `i` of the number of a ray. -/
def rayDigit (p i : Nat) : Nat := (p.shiftRight (Nat.mul 192 i)).mod (2 ^ 192)

/-- The rays open the solids: the velocities to the inside of all sides are at least `κ` times the size of the ray. -/
def leafOK (R : InsideSpeeds) : List Ray → Bool
  | [] => true
  | r :: L =>
    Nat.ble r.size (2 ^ 68) &&
    letNat (((((((rayDigit r.num 0).mul R.a).add ((rayDigit r.num 1).mul R.b)).add ((rayDigit r.num 2).mul R.c)).add
      ((rayDigit r.num 3).mul R.d)).add ((rayDigit r.num 4).mul R.e)).add ((rayDigit r.num 5).mul R.f) |>.add ((rayDigit r.num 6).mul R.shift)) fun P =>
    letNat (R.total.add (R.bounds.mul r.size)) fun N => Nat.ble N P && (Nat.land (P.sub N) R.signs).beq 0 && leafOK R L

/-! ## Trees -/

/-- A decomposition of a cone and of a box.
* `leaf i`: the rule with the number `i` serves the cone.
* `cut D s t`: `s` is for the part of the cone where the form `D` is `≤ 0`, and `t` for the part where it is `≥ 0`.
* `halve i R s R' t`: `s` with the rules `R` is for the lower half of the box, for the coordinate `i`, and `t` with the rules `R'` for the upper half.
* `outside`: no solid of the 49 cubes is in the box. -/
inductive ConeTree
  | leaf (i : Nat)
  | cut (D : Nat) (s t : ConeTree)
  | halve (i : Nat) (R : List Nat) (s : ConeTree) (R' : List Nat) (t : ConeTree)
  | outside

/-- Half of a box: the upper half for the coordinate `i`, or the lower one (a little more if the side is odd). -/
def _root_.NearSept.Cube.Box.half (b : Box) (i : Nat) (up : Bool) : Box :=
  let s (c h : Int) : Int := match up with
    | true => c + h / 2
    | false => c - h / 2
  let r (h : Int) : Int := (h + 1) / 2
  match i with
  | 0 => ⟨⟨s b.center.x b.radius.x, b.center.y, b.center.z⟩, ⟨r b.radius.x, b.radius.y, b.radius.z⟩⟩
  | 1 => ⟨⟨b.center.x, s b.center.y b.radius.y, b.center.z⟩, ⟨b.radius.x, r b.radius.y, b.radius.z⟩⟩
  | _ => ⟨⟨b.center.x, b.center.y, s b.center.z b.radius.z⟩, ⟨b.radius.x, b.radius.y, r b.radius.z⟩⟩

/-- The box does not meet the cube with the center `c` and the side 32, except at the boundary. -/
def _root_.NearSept.Cube.Box.avoids (b : Box) (c : Int3) : Bool :=
  decide (16 + b.radius.x ≤ (c.x - b.center.x).natAbs) || decide (16 + b.radius.y ≤ (c.y - b.center.y).natAbs) ||
    decide (16 + b.radius.z ≤ (c.z - b.center.z).natAbs)

/-- The test of a tree on the box `b` with the rules `Q`, and on the cone with `d` walls and the rays `R`. -/
def treeOK (B : Basis) (H : List (List HoldCode)) : ConeTree → Box → List InsideSpeeds → Nat → List Ray → Bool
  | .leaf i, _, Q, _, R => leafOK (Q.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩) R
  | .cut D s t, b, Q, d, R =>
    cutCone D d R (fun R => letNat (d.add 1) fun d => treeOK B H s b Q d R) (fun R => letNat (d.add 1) fun d => treeOK B H t b Q d R)
  | .halve i L s L' t, b, _, d, R =>
    (withVertices B (b.half i false).family fun V => rulesOK B H V L fun Q => treeOK B H s (b.half i false) Q d R) &&
    (withVertices B (b.half i true).family fun V => rulesOK B H V L' fun Q => treeOK B H t (b.half i true) Q d R)
  | .outside, b, _, _, _ => cubeCenters.all b.avoids

/-! ## Boxes

The half space `0 ≤ y₀` has 32 orthants. The kernel keeps all numbers of a theorem in memory, so there are several theorems for each box: most of them for some
of the orthants, and some for a part of one orthant. -/

/-- The unit vector with the number `i`, or its negative, if the binary digit `i` of `s` is 0. -/
def unitRay (s i : Nat) : Ray :=
  match (s.div (2 ^ i)).mod 2 with
  | 0 => ⟨(offset.sub (2 ^ (192 * i))).add (2 ^ 1152), 1, 2 ^ i⟩
  | _ => ⟨(offset.add (2 ^ (192 * i))).sub (2 ^ 1152), 1, 2 ^ i⟩

/-- The rays of the orthant `s`. The binary digits of `s` say which coordinates are nonnegative. -/
def orthantRays (s : Nat) : List Ray := [unitRay s 0, unitRay s 1, unitRay s 2, unitRay s 3, unitRay s 4, unitRay s 5]

/-- Test one tree for each of the orthants `s`, `s + 2`, .. (if `s` is odd, the first coordinate is nonnegative in all of them). -/
def orthantsOK (B : Basis) (H : List (List HoldCode)) (b : Box) (Q : List InsideSpeeds) : List ConeTree → Nat → Bool
  | [], _ => true
  | t :: L, s => treeOK B H t b Q 6 (orthantRays s) && orthantsOK B H b Q L (s.add 2)

/-- A *path* goes down in a tree. At each form of the list it goes to the part where the form is `≥ 0` (`true`) or `≤ 0` (`false`). The test is `k` for the
cone at the end of the path. -/
def pathEnd (k : Nat → List Ray → Bool) : List (Nat × Bool) → Nat → List Ray → Bool
  | [], d, R => k d R
  | (D, false) :: P, d, R => cutCone D d R (fun R => letNat (d.add 1) fun d => pathEnd k P d R) fun _ => true
  | (D, true) :: P, d, R => cutCone D d R (fun _ => true) fun R => letNat (d.add 1) fun d => pathEnd k P d R

/-- The test is `k` for the cones beside a path: at each form, the part to which the path does not go. They have the trees `T`. -/
def besidePath (k : ConeTree → Nat → List Ray → Bool) : List (Nat × Bool) → List ConeTree → Nat → List Ray → Bool
  | [], _, _, _ => true
  | (D, false) :: P, t :: T, d, R =>
    cutCone D d R (fun R => letNat (d.add 1) fun d => besidePath k P T d R) fun R => letNat (d.add 1) fun d => k t d R
  | (D, true) :: P, t :: T, d, R =>
    cutCone D d R (fun R => letNat (d.add 1) fun d => k t d R) fun R => letNat (d.add 1) fun d => besidePath k P T d R
  | _ :: _, [], _, _ => false

/-- The rules `R` with the outlines `H` pass their test for the box `b`, and `k` is true for their numbers. -/
def withRules (b : Box) (H : List (List HoldCode)) (R : List Nat) (k : Basis → List InsideSpeeds → Bool) : Bool :=
  letSigned basis.one fun o => letSigned basis.x fun x => letSigned basis.y fun y => letSigned basis.z fun z =>
  withVertices ⟨o, x, y, z⟩ b.family fun V => rulesOK ⟨o, x, y, z⟩ H V R (k ⟨o, x, y, z⟩)

/-- `T` has trees for the `n` orthants `s`, `s + 2`, .. -/
def orthantsPass (b : Box) (s n : Nat) (H : List (List HoldCode)) (R : List Nat) (T : List ConeTree) : Bool :=
  T.length.beq n && withRules b H R fun B Q => orthantsOK B H b Q T s

/-- `T` has one tree, for the cone at the end of the path `P` in the orthant `s`. -/
def pathEndPasses (b : Box) (s : Nat) (P : List (Nat × Bool)) (H : List (List HoldCode)) (R : List Nat) : List ConeTree → Bool
  | [t] => withRules b H R fun B Q => pathEnd (treeOK B H t b Q) P 6 (orthantRays s)
  | _ => false

/-- `T` has trees for the cones beside the path `P` in the orthant `s`. -/
def besidePathPasses (b : Box) (s : Nat) (P : List (Nat × Bool)) (H : List (List HoldCode)) (R : List Nat) (T : List ConeTree) : Bool :=
  withRules b H R fun B Q => besidePath (fun t => treeOK B H t b Q) P T 6 (orthantRays s)

/-- The orthants 1, 3, .. up to `s - 2` have trees that pass the test. So `Tested b 65` is the whole test of a box. -/
inductive Tested (b : Box) : Nat → Prop
  | none : Tested b 1
  /-- One theorem for the next `n` orthants. -/
  | more {s n : Nat} : Tested b s → (∃ H R T, orthantsPass b s n H R T = true) → Tested b (s + 2 * n)
  /-- Three theorems for the next orthant: at the end of a path `P`, the two halves of the box have their own trees and rules. -/
  | split {s i : Nat} {P : List (Nat × Bool)} : Tested b s → (∃ H R T, besidePathPasses b s P H R T = true) →
      (∃ H R T, pathEndPasses (b.half i false) s P H R T = true) → (∃ H R T, pathEndPasses (b.half i true) s P H R T = true) → Tested b (s + 2)

end NearSept.Within
