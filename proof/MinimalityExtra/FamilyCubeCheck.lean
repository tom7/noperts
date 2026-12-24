module

/-!
# A checker for the mirror-odd displacements of a cube of solids

A cube of solids: seven points with the symmetry of the Septopert, whose coordinates are affine functions of three
parameters `t` with `|tᵢ| ≤ 1` (`Mem`).  A mirror-odd displacement (after subtraction of a rigid motion) is given by six
real numbers, the velocities of the vertices 1 and 4.

A `FTree` cuts the space of these six numbers along hyperplanes into cones.  The checker computes the extreme rays of
every cone by double description (`St.clip`).  A leaf gives one view, for every vertex a triangle that catches it, and
one motion for each ray, in the order in which the checker finds the rays.  Two motions for the same view can be added,
so the motions of the rays serve the cone.  What a leaf claims are inequalities between polynomials of degree 2 in `t`;
they are tested by the size of their coefficients, in integers.

This file has only definitions and imports nothing, so that a small program can run it.  The proof that the test is
correct is in `FamilyCubeSound.lean`.
-/

@[expose] public section

namespace NearSept.Cube

/-- Six integers: a displacement, or a linear form on displacements. -/
structure V6 where
  (a b c d e f : Int)
deriving DecidableEq, Inhabited

namespace V6
def dot (u v : V6) : Int := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d + u.e * v.e + u.f * v.f
def neg (u : V6) : V6 := ⟨-u.a, -u.b, -u.c, -u.d, -u.e, -u.f⟩
def smul (n : Int) (u : V6) : V6 := ⟨n * u.a, n * u.b, n * u.c, n * u.d, n * u.e, n * u.f⟩
/-- `p u + q v`. -/
def lin (p : Int) (u : V6) (q : Int) (v : V6) : V6 :=
  ⟨p * u.a + q * v.a, p * u.b + q * v.b, p * u.c + q * v.c, p * u.d + q * v.d, p * u.e + q * v.e, p * u.f + q * v.f⟩
def zero : V6 := ⟨0, 0, 0, 0, 0, 0⟩
def gcd (u : V6) : Nat := (((((u.a.gcd u.b).gcd u.c.natAbs).gcd u.d.natAbs).gcd u.e.natAbs).gcd u.f.natAbs)
/-- Divide by a common factor. -/
def prim (u : V6) : V6 :=
  let g : Int := u.gcd
  let r : V6 := ⟨u.a / g, u.b / g, u.c / g, u.d / g, u.e / g, u.f / g⟩
  if 0 < g ∧ r.smul g = u then r else u
end V6

/-! ## Double description -/

/-- The rows that vanish at `v`, as binary digits. -/
def mask : List V6 → V6 → Nat
  | [], _ => 0
  | h :: K, v => 2 * mask K v + if h.dot v = 0 then 1 else 0

/-- A ray and the rows that vanish on it. -/
structure Ray where
  (v : V6) (m : Nat)

/-- No ray lies in the smallest face of another one. -/
def irrOK (R : List Ray) : Bool := R.all fun r => R.all fun s => r.m &&& s.m != r.m || r.m == s.m

/-- The rays with these rows span an edge: no third ray lies in the smallest face of both. -/
def adjacent (R : List Ray) (i j : Nat) : Bool :=
  let c := i &&& j
  R.all fun k => c &&& k.m != c || k.m == i || k.m == j

/-- The new rays on the hyperplane `a = 0`. -/
def newRays (R : List Ray) (a : V6) : List Ray :=
  let N := R.filter fun r => decide (a.dot r.v < 0)
  (R.filter fun r => decide (0 < a.dot r.v)).flatMap fun i =>
    let x := a.dot i.v
    N.filterMap fun j =>
      if adjacent R i.m j.m then some ⟨(V6.lin x j.v (-(a.dot j.v)) i.v).prim, 2 * (i.m &&& j.m) + 1⟩ else none

/-- The old rays that satisfy `0 ≤ a`. -/
def oldRays (R : List Ray) (a : V6) : List Ray :=
  R.filterMap fun r =>
    let x := a.dot r.v
    if 0 ≤ x then some ⟨r.v, 2 * r.m + if x = 0 then 1 else 0⟩ else none

/-- A cone: only its rows, or its rows together with its extreme rays. -/
inductive St
  | rows (K : List V6)
  | dd (K : List V6) (R : List Ray)

/-- Add the inequality `0 ≤ a` to a cone with known rays. -/
def clipD (K : List V6) (R : List Ray) (a : V6) : St :=
  if R.all fun r => decide (0 ≤ a.dot r.v) then .dd K R
  else if irrOK R then .dd (a :: K) (oldRays R a ++ newRays R a)
  else .rows (a :: K)

/-- The next step of `findBasis`: use the row `h` to remove one of the lines `Ln`. -/
def basisStep (h : V6) : List V6 × List (V6 × V6) × List V6 → List V6 × List (V6 × V6) × List V6
  | (Ln, B, rest) =>
    match Ln.find? fun l => h.dot l != 0 with
    | none => (Ln, B, rest ++ [h])
    | some l =>
      let l' := if h.dot l < 0 then l.neg else l
      let z := h.dot l'
      let p := fun r : V6 => (V6.lin z r (-(h.dot r)) l').prim
      ((Ln.erase l).map p, (B.map fun q => (q.1, p q.2)) ++ [(h, l')], rest)

/-- Six independent rows with the dual basis, and the other rows.  (The result is tested by `basisOK`.) -/
def findBasis (K : List V6) : List V6 × List (V6 × V6) × List V6 :=
  K.reverse.foldl (fun s h => basisStep h s)
    ([⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩],
      [], [])

/-- `Σ c rₓ h` over the triples `(c, h, r)`, where `x` is one of the six coordinates. -/
def dual (x : V6 → Int) : List (Int × V6 × V6) → V6
  | [] => .zero
  | q :: L => V6.lin (q.1 * x q.2.2) q.2.1 1 (dual x L)

/-- The rows `h` and the rays `r` are dual to each other: `Σ c h(y) r = D y` for all `y`. -/
def basisOK (D : Int) (L : List (Int × V6 × V6)) : Bool :=
  decide (0 < D) && L.all (fun q => decide (0 ≤ q.1)) && L.all (fun q => L.all fun s => decide (0 ≤ q.2.1.dot s.2.2)) &&
  decide (dual V6.a L = ⟨D, 0, 0, 0, 0, 0⟩) && decide (dual V6.b L = ⟨0, D, 0, 0, 0, 0⟩) &&
  decide (dual V6.c L = ⟨0, 0, D, 0, 0, 0⟩) && decide (dual V6.d L = ⟨0, 0, 0, D, 0, 0⟩) &&
  decide (dual V6.e L = ⟨0, 0, 0, 0, D, 0⟩) && decide (dual V6.f L = ⟨0, 0, 0, 0, 0, D⟩)

/-- `clipD` for a cone with known rays; nothing happens to other ones. -/
def St.clipD : St → V6 → St
  | .dd K R, a => Cube.clipD K R a
  | .rows K, _ => .rows K

/-- Add the inequality `0 ≤ a` to a cone.  The rays are computed as soon as there are six independent rows. -/
def St.clip : St → V6 → St
  | .dd K R, a => Cube.clipD K R a
  | .rows K, a =>
    let K' := a :: K
    let s := findBasis K'
    let D := (s.2.1.map fun q => q.1.dot q.2).foldl (· * ·) 1
    let L := s.2.1.map fun q => (D / q.1.dot q.2, q.1, q.2)
    let K₀ := L.map fun q => q.2.1
    if basisOK D L && K₀.all (K'.contains ·) && s.2.2.all (K'.contains ·) then
      s.2.2.foldl St.clipD (.dd K₀ (L.map fun q => ⟨q.2.2, mask K₀ q.2.2⟩))
    else .rows K'

/-! ## Polynomials on the cube -/

/-- The affine function `p + q t₀ + r t₁ + s t₂`. -/
structure L4 where
  (p q r s : Int)

namespace L4
def sub (u v : L4) : L4 := ⟨u.p - v.p, u.q - v.q, u.r - v.r, u.s - v.s⟩
/-- `m u - n v`. -/
def comb (m : Int) (u : L4) (n : Int) (v : L4) : L4 :=
  ⟨m * u.p - n * v.p, m * u.q - n * v.q, m * u.r - n * v.r, m * u.s - n * v.s⟩
def addc (u : L4) (c : Int) : L4 := ⟨u.p + c, u.q, u.r, u.s⟩
end L4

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

/-- The polynomial is positive for `|tᵢ| ≤ 1`, by the size of its coefficients. -/
def Q10.pos (u : Q10) : Bool :=
  decide (0 < u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs + min u.qq 0 + min u.rr 0 + min u.ss 0
    - u.qr.natAbs - u.qs.natAbs - u.rs.natAbs)

/-! ## The leaves -/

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
deriving DecidableEq, Inhabited

/-- The motion with angular velocity `(o₀, o₁, o₂)` and velocity `(t₀, t₁, t₂)`, for `q` times the displacement. -/
structure Motion where
  (q o₀ o₁ o₂ t₀ t₁ t₂ : Int)

/-- The odd displacement of the vertex `c`. -/
def disp (r : V6) : Fin 7 → I3
  | 1 => ⟨r.a, r.b, r.c⟩
  | 2 => ⟨-r.a, -r.c, -r.b⟩
  | 4 => ⟨r.d, r.e, r.f⟩
  | 5 => ⟨-r.d, -r.f, -r.e⟩
  | _ => ⟨0, 0, 0⟩

/-- The velocity of the vertex `c`. -/
def vel (M : Mem) (r : V6) (m : Motion) (c : Fin 7) : L3 :=
  let d := disp r c
  let x := M.x c
  ⟨(L4.comb m.o₁ x.z m.o₂ x.y).addc (m.q * d.x + m.t₀), (L4.comb m.o₂ x.x m.o₀ x.z).addc (m.q * d.y + m.t₁),
    (L4.comb m.o₀ x.y m.o₁ x.x).addc (m.q * d.z + m.t₂)⟩

/-- The edge from the vertex `a` to the vertex `b`. -/
def edge (M : Mem) (a b : Fin 7) : L3 :=
  let u := M.x a
  let v := M.x b
  ⟨v.x.sub u.x, v.y.sub u.y, v.z.sub u.z⟩

/-- The normal, in the picture, of the side from `a` to `b`: view × edge. -/
def side (M : Mem) (w : I3) (a b : Fin 7) : L3 :=
  let e := edge M a b
  ⟨L4.comb w.y e.z w.z e.y, L4.comb w.z e.x w.x e.z, L4.comb w.x e.y w.y e.x⟩

/-- `c` lies strictly left of the side from `a` to `b`. -/
def left (M : Mem) (w : I3) (c a b : Fin 7) : Bool := ((side M w a b).dot (edge M a c)).pos

/-- How a vertex is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners
`a`, `b`. -/
inductive Hold
  | inner (a b d : Fin 7)
  | corner (a b : Fin 7)

/-- The motion of every ray moves the vertex `c` to the left of the sides with the normals `n`, `n'`. -/
def rowsOK (M : Mem) (c : Fin 7) (n n' : L3) : List Ray → List Motion → Bool
  | [], [] => true
  | r :: R, m :: L =>
    let v := vel M r.v m c
    (n.dot v).pos && (n'.dot v).pos && rowsOK M c n n' R L
  | _, _ => false

def Hold.ok (M : Mem) (w : I3) (R : List Ray) (L : List Motion) (c : Fin 7) : Hold → Bool
  | inner a b d => left M w d a b && left M w c a b && left M w c b d && left M w c d a
  | corner a b => left M w b c a && rowsOK M c (side M w c a) (side M w b c) R L

/-- A decomposition of a cone.
* `empty`: the cone is `{0}`.
* `leaf w C L`: the view `w`, how every vertex is caught, and a motion for every ray.
* `cut u s t`: `s` for the part `u ≤ 0`, `t` for the part `0 ≤ u`. -/
inductive FTree
  | empty
  | leaf (w : I3) (C : List Hold) (L : List Motion)
  | cut (u : V6) (s t : FTree)

/-- The test of a tree on a cone. -/
def check (M : Mem) : FTree → St → Bool
  | .empty, .dd _ R => R.isEmpty
  | .leaf w C L, .dd _ R => decide (w ≠ ⟨0, 0, 0⟩) && L.all (fun m => decide (0 < m.q)) && L.length == R.length &&
      (List.finRange 7).all fun c => match C[c.val]? with
        | none => false
        | some k => k.ok M w R L c
  | .cut u s t, S => check M s (S.clip u.neg) && check M t (S.clip u)
  | _, .rows _ => false

/-! ## The family -/

/-- The cube of the family with centre `(x, y, z)` and half side 16. -/
def member (c : I3) : Mem where
  a := ⟨-94063800 + 17512 * c.x, 16 * 17512, 0, 0⟩
  b := ⟨32765100 + 1029 * c.x + 15463 * c.y, 16 * 1029, 16 * 15463, 0⟩
  c := ⟨70396800 + 9724 * c.x - 14470 * c.y + 13044 * c.z, 16 * 9724, -(16 * 14470), 16 * 13044⟩
  d := ⟨4778800 - 5437 * c.x - 7481 * c.y - 14137 * c.z, -(16 * 5437), -(16 * 7481), -(16 * 14137)⟩
  h := ⟨-51420700 - 18421 * c.x - 1495 * c.y + 15230 * c.z, -(16 * 18421), -(16 * 1495), 16 * 15230⟩

/-- The test of a cube: `t` decomposes the half space `0 ≤ u`. -/
def cubeOK (c : I3) (u : V6) (t : FTree) : Bool := check (member c) t ((St.rows []).clip u)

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

/-- Every one of the 49 cubes has a decomposition that passes the test.  This is what the program
`checkSeptopertFamilyCubes` finds out. -/
def CubeTablesValid : Prop := ∀ c ∈ centres, ∃ (u : V6) (t : FTree), cubeOK c u t = true

end NearSept.Cube
