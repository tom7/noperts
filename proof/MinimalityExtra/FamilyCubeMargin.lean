module

public import MinimalityExtra.FamilyCubeCheck

/-!
# A checker for displacements of a given size

`FamilyCubeCheck.lean` tests that every odd displacement of a solid opens it at first order.  This says nothing about
the size of the displacements.  The additional test here, for every leaf of a tree, is for all displacements that move
no vertex by more than `e` (in the units of the coordinates).  It uses the same tree and the same motions.

For a displacement `y` of the cone of the leaf, let `W` be the angular velocity of the sum of motions that serves it.
The outer solid is turned by `-W/2` and the inner one, which is the mirror image, by `W/2`.  Then the terms of
order `|W|²` are the same for both, and what remains are products of a small motion with `e`, or of two small motions.
The test compares these with the velocities at first order:

* `height`: a linear form that is positive on the rays.  It bounds how often a displacement can use the motion of a ray.
* `drift`: a number `b` such that the vertices move by at most `b` in the picture, relative to the solid of the family.
* `Hold.stable`: no vertex crosses a side of its triangle when the vertices move that far.
* `Hold.gains`: at the corners, the velocity to the inside is greater than the sum of all terms of higher order.

Like `FamilyCubeCheck.lean`, this file has only definitions and imports no library.
-/

@[expose] public section

namespace NearSept.Cube

/-! ## Lengths -/

/-- Newton's iteration for the square root. -/
def newton : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | k + 1, n, g => let h := (g + n / g) / 2; if h < g then newton k n h else g

/-- About the square root. -/
def root (n : Nat) : Nat := newton 200 n (2 ^ (n.log2 / 2 + 1))

/-- At least the square root. -/
def rootUp (n : Nat) : Nat := let s := root n + 1; if n ≤ s * s then s else n

/-- At most the square root. -/
def rootDown (n : Nat) : Nat := let s := root n; if s * s ≤ n then s else 0

/-- An upper bound for the length of `(x, y, z)`. -/
def len3 (x y z : Int) : Nat := rootUp (x * x + y * y + z * z).toNat

/-- An upper bound for the length of the vector on the cube. -/
def L3.len (u : L3) : Nat :=
  len3 u.x.p u.y.p u.z.p + len3 u.x.q u.y.q u.z.q + len3 u.x.r u.y.r u.z.r + len3 u.x.s u.y.s u.z.s

/-- A lower bound for the polynomial on the cube; compare `Q10.pos`. -/
def Q10.low (u : Q10) : Int :=
  u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs + min u.qq 0 + min u.rr 0 + min u.ss 0
    - u.qr.natAbs - u.qs.natAbs - u.rs.natAbs

/-- `w × v`. -/
def I3.cross (w : I3) (v : L3) : L3 :=
  ⟨L4.comb w.y v.z w.z v.y, L4.comb w.z v.x w.x v.z, L4.comb w.x v.y w.y v.x⟩

/-! ## The test of a leaf -/

/-- A linear form that is positive on the rays, if there is one that is easy to find. -/
def height : List Ray → V6
  | [] => .zero
  | r :: R =>
    let v := r.v
    let h := height R
    let n : Int := (v.a.natAbs + v.b.natAbs + v.c.natAbs + v.d.natAbs + v.e.natAbs + v.f.natAbs : Nat)
    ⟨h.a + v.a * 1048576 / n, h.b + v.b * 1048576 / n, h.c + v.c * 1048576 / n, h.d + v.d * 1048576 / n,
      h.e + v.e * 1048576 / n, h.f + v.f * 1048576 / n⟩

/-- An upper bound for the length. -/
def V6.len (u : V6) : Nat := rootUp (u.dot u).toNat

/-- The numbers for a leaf: the size `e` of the displacements, the linear form `h`, an upper bound `P` for its values,
upper and lower bounds `n`, `l` for the length of the view, and the drift `b`. -/
structure Sizes where
  (e : Nat) (h : V6) (P n l b : Nat)

/-- The sum of the motions is slow, and the vertices do not drift more than `b`. -/
def slow (M : Mem) (w : I3) (S : Sizes) (r : V6) (m : Motion) : Bool :=
  let v := m.q * S.h.dot r
  decide ((2 * len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂) * S.P : Nat) ≤ v) &&
  (List.finRange 7).all fun c =>
    decide ((((w.cross (vel M r m c)).len * S.P : Nat) : Int) ≤ (S.b - 2 * (S.e + 3) - 1 : Nat) * (2 * S.l) * v)

/-- The drift that `slow` needs. -/
def drift (M : Mem) (w : I3) (S : Sizes) : List Ray → List Motion → Nat
  | r :: R, m :: L =>
    let v := (m.q * S.h.dot r.v).toNat
    (List.finRange 7).foldl (fun b c => max b ((w.cross (vel M r.v m c)).len * S.P / (2 * S.l * v) + 1)) (drift M w S R L)
  | _, _ => 0

/-- The velocity `v` to the left of the side with the normal `n` is greater than the terms of higher order. -/
def gain (S : Sizes) (n v : L3) (o t : Nat) : Bool :=
  decide ((((S.e + 3) * o * (n.len + S.b * S.n) + 1024 * S.b * t : Nat) : Int) < 1024 * (n.dot v).low)

/-- `c` stays left of the side from `a` to `b`. -/
def stays (M : Mem) (w : I3) (S : Sizes) (c a b : Fin 7) : Bool :=
  let n := side M w a b
  let s := 2 * S.b
  decide (((s * (n.len + (side M w a c).len) + s * s * S.n : Nat) : Int) < (n.dot (edge M a c)).low)

def Hold.stable (M : Mem) (w : I3) (S : Sizes) (c : Fin 7) : Hold → Bool
  | inner a b d => stays M w S d a b && stays M w S c a b && stays M w S c b d && stays M w S c d a
  | corner a b => stays M w S b c a

def Hold.gains (M : Mem) (w : I3) (S : Sizes) (c : Fin 7) (r : V6) (m : Motion) : Hold → Bool
  | inner _ _ _ => true
  | corner a b =>
    let v := vel M r m c
    let o := len3 (1024 * m.o₀) (1024 * m.o₁) (1024 * m.o₂)
    let t := (w.cross v).len
    gain S (side M w c a) v o t && gain S (side M w b c) v o t

/-- The sizes for a leaf. -/
def sizes (e : Nat) (M : Mem) (w : I3) (R : List Ray) (L : List Motion) : Sizes :=
  let h := height R
  let q := (w.x * w.x + w.y * w.y + w.z * w.z).toNat
  let S : Sizes := ⟨e, h, 3 * e * h.len, rootUp q, rootDown q, 0⟩
  { S with b := 2 * (e + 3) + 1 + drift M w S R L }

/-- The test of a leaf for displacements of size `e`, in addition to `check`. -/
def leafOK (e : Nat) (M : Mem) (w : I3) (C : List Hold) (R : List Ray) (L : List Motion) : Bool :=
  let S := sizes e M w R L
  decide (0 < S.l) &&
  ((List.finRange 7).all fun c => match C[c.val]? with
    | none => false
    | some k => k.stable M w S c) &&
  (R.zip L).all fun p => decide (0 < p.2.q) && slow M w S p.1.v p.2 &&
    (List.finRange 7).all fun c => match C[c.val]? with
      | none => false
      | some k => k.gains M w S c p.1.v p.2

/-- The test of a tree on a cone, for displacements of size `e`; compare `check`. -/
def checkSize (e : Nat) (M : Mem) : FTree → St → Bool
  | .empty, .dd _ R => R.isEmpty
  | .leaf w C L, .dd _ R => L.length == R.length && leafOK e M w C R L
  | .cut u s t, S => checkSize e M s (S.clip u.neg) && checkSize e M t (S.clip u)
  | _, .rows _ => false

/-- The test of a cube: `t` decomposes the half space `0 ≤ u`. -/
def cubeSizeOK (e : Nat) (c : I3) (u : V6) (t : FTree) : Bool := checkSize e (member c) t ((St.rows []).clip u)

/-- Every one of the 49 cubes has a decomposition that passes the test for displacements of size `e`.  The program
`checkSeptopertFamilyWithin` finds out that this is true for `e = 800`. -/
def CubeTablesValidFor (e : Nat) : Prop := ∀ c ∈ centres, ∃ (u : V6) (t : FTree), cubeSizeOK e c u t = true

end NearSept.Cube
