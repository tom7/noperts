module

public import Minimality.OctaTools
public import Minimality.SignCore.Signs

@[expose] public section

/-!
# Sign cores (2): the numbers of a solid

A solid is given by its vertices `x 0`, `x 1`, … and outer normals `N 0`, `N 1`, … of its faces. The basis vectors are the differences `x a - x b`, with the code `8 a + b`, and
the normals `N t`, with the code `64 + t`. The numbers that we talk about are inner products and determinants of basis vectors, and inner products of two cross products.

The combinatorial type forces relations between the signs of these numbers. `dotNames`, `detNames` and `wedgeNames` list for a number other numbers that have the same or the opposite
sign, in particular the number 1 if the sign is forced. All of them are sound: `dotNames_sound`, `detNames_sound`, `wedgeNames_sound`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.SignCore

/-! ### The type and its solids -/

/-- A face: the set of its vertices as a bit mask, and the places of the vertices in the cyclic order (counterclockwise from outside), three bits for each vertex. -/
structure Face where
  mask : ℕ
  places : ℕ

namespace Face

/-- The vertex is on the face. -/
def has (f : Face) (p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight f.mask p) 1) 1

/-- The orientation of three vertices of the face. -/
def turn (f : Face) (a b c : ℕ) : SignType :=
  force (at3 f.places a) fun i => force (at3 f.places b) fun j => force (at3 f.places c) fun k =>
    bif Nat.beq i j || Nat.beq j k || Nat.beq i k then 0
    else bif xor (Nat.blt i j) (xor (Nat.blt j k) (Nat.blt k i)) then -1 else 1

end Face

/-- The face with the number `t`. -/
def face (F : List Face) (t : ℕ) : Face := F.getD t ⟨0, 0⟩

/-- `x` and `N` are the vertices and the normals of a solid with the faces `F`. -/
structure Solid (F : List Face) (x N : ℕ → ℝ³) : Prop where
  lt : ∀ {t a}, (face F t).has a = true → a < 7
  plane : ∀ {t a b}, (face F t).has a = true → (face F t).has b = true → ⟪N t, x a - x b⟫ = 0
  above : ∀ {t a b}, (face F t).has a = true → (face F t).has b = false → b < 7 → 0 < ⟪N t, x a - x b⟫
  turn : ∀ {t a b c}, (face F t).has a = true → (face F t).has b = true → (face F t).has c = true →
    SignType.sign (det3 (x a - x b) (x a - x c) (N t)) = (face F t).turn a b c
  vertex_ne : ∀ {a b}, a < 7 → b < 7 → a ≠ b → x a ≠ x b
  normal_ne : ∀ {t}, t < F.length → N t ≠ 0

/-- The basis vector with this code. -/
noncomputable def vec (x N : ℕ → ℝ³) (v : ℕ) : ℝ³ := if v < 64 then x (v / 8) - x (v % 8) else N (v - 64)

/-- The code of `x a - x b`. -/
def edge (a b : ℕ) : ℕ := Nat.add (Nat.mul 8 a) b

/-! ### Keys -/

/-- A number: an inner product, a determinant, an inner product of two cross products, or 1. -/
inductive Key where
  | dot (a b : ℕ)
  | det (a b c : ℕ)
  | wedge (a b c d : ℕ)
  | one

/-- The number. -/
noncomputable def Key.val (v : ℕ → ℝ³) : Key → ℝ
  | .dot a b => ⟪v a, v b⟫
  | .det a b c => det3 (v a) (v b) (v c)
  | .wedge a b c d => ⟪cross (v a) (v b), cross (v c) (v d)⟫
  | .one => 1

/-- A sign and a number. -/
abbrev Name := SignType × Key

/-- The sign of `r` is the sign of the named number, up to the sign of the name. -/
def Named (v : ℕ → ℝ³) (r : ℝ) (n : Name) : Prop := SignType.sign r = n.1 * SignType.sign (n.2.val v)

/-- The names of `s r` from those of `r`. -/
def scale (s : SignType) (ns : List Name) : List Name := ns.map fun n => (s * n.1, n.2)

/-! ### Cross products with a known direction -/

/-- The first `some` among `f (n - 1)`, …, `f 0`. -/
def first {α : Type} (f : ℕ → Option α) : ℕ → Option α :=
  Nat.rec none fun n rest => match f n with
    | some a => some a
    | none => rest

theorem first_succ {α : Type} (f : ℕ → Option α) (n : ℕ) : first f (n + 1) = match f n with
    | some a => some a
    | none => first f n := rfl

/-- The sign of a difference of numbers with these signs, if it is known. -/
def minus : SignType → SignType → Option SignType
  | s, 0 => some s
  | 0, s => some (-s)
  | 1, -1 => some 1
  | -1, 1 => some (-1)
  | _, _ => none

/-- The sign is not zero. -/
def known : SignType → Bool
  | 0 => false
  | _ => true

/-- The set of these four points. -/
def points (a b c d : ℕ) : ℕ := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d))

/-- All of these points are on the face. -/
def Face.contains (f : Face) (P : ℕ) : Bool := Nat.beq (Nat.land P f.mask) P

/-- The normal in whose direction the cross product of two edges of a face points. -/
def dirEdges (F : List Face) (a b c d : ℕ) : Option (SignType × ℕ) :=
  force (points a b c d) fun P => first (fun t => bif (face F t).contains P then
    ((minus ((face F t).turn a b d) ((face F t).turn a b c)).map fun s => (s, Nat.add 64 t)) else none) F.length

/-- The edge in whose direction the cross product of the normals of two adjacent faces points. -/
def dirNormals (F : List Face) (s t : ℕ) : Option (SignType × ℕ) :=
  force (Nat.land (face F s).mask (face F t).mask) fun P => force (Nat.log2 P) fun b => force (Nat.log2 (Nat.sub P (Nat.shiftLeft 1 b))) fun a =>
    force (Nat.log2 (Nat.sub (face F s).mask P)) fun c =>
      bif Nat.beq P (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) && !Nat.beq a b && (face F s).has c && !(face F t).has c then
        some (-(face F s).turn a b c, edge a b) else none

/-- The basis vector in whose direction, up to a sign, the cross product of two basis vectors points. -/
def dir (F : List Face) (u v : ℕ) : Option (SignType × ℕ) :=
  bif Nat.blt u 64 then
    bif Nat.blt v 64 then dirEdges F (Nat.div u 8) (Nat.mod u 8) (Nat.div v 8) (Nat.mod v 8) else none
  else bif Nat.blt v 64 then none else dirNormals F (Nat.sub u 64) (Nat.sub v 64)

/-! ### Inner products -/

/-- The name `det u v w`, where `u` and `v` are in order. -/
def detName (s : SignType) (u v w : ℕ) : Name := bif Nat.blt u v then (s, .det u v w) else (-s, .det v u w)

/-- The edge `a b` can be opposite to a side `c d` of the face `n` in a quadrilateral `t`. Then the sign of the inner product with the normal of `n` says on which side of the
quadrilateral the lines meet. -/
def oppositeNames (F : List Face) (a b n : ℕ) : List Name :=
  match first (fun t => force (Nat.land (face F t).mask (face F n).mask) fun P => force (Nat.log2 P) fun d => force (Nat.log2 (Nat.sub P (Nat.shiftLeft 1 d))) fun c =>
      bif (face F t).has a && (face F t).has b && (face F t).has c && (face F t).has d && (face F n).has c && (face F n).has d && !(face F n).has a && known ((face F t).turn c d a) then
        some (detName ((face F t).turn c d a) (edge c d) (edge a b) (Nat.add 64 t)) else none) F.length with
  | some n => [n]
  | none => []

/-- The other two ways to write the determinant of three normals, of which two belong to faces that meet in the edge `u`. -/
def edgeNormalNames (F : List Face) (u n : ℕ) : List (SignType × ℕ × ℕ) :=
  (1, u, n) :: match first (fun s => match first (fun t => bif Nat.blt t s then match dirNormals F s t with
        | some (r, e) => bif Nat.beq e u && known r then some (r, t) else none
        | none => none else none) F.length with
      | some (r, t) => some (r, s, t)
      | none => none) F.length with
    | some (r, s, t) =>
      (match dirNormals F t n with | some (r', e) => [(r * r', e, s)] | none => []) ++
      (match dirNormals F n s with | some (r', e) => [(r * r', e, t)] | none => [])
    | none => []

/-- The inner product of an edge and a normal. -/
def dotEdgeNormal (F : List Face) (a b n : ℕ) : List Name :=
  bif (face F n).has a then bif (face F n).has b then [(0, .one)] else [(1, .one)]
  else bif (face F n).has b then [(-1, .one)]
  else (edgeNormalNames F (edge a b) n).flatMap fun (s, e, m) =>
    scale s ((1, .dot e (Nat.add 64 m)) :: bif Nat.blt e 64 then oppositeNames F (Nat.div e 8) (Nat.mod e 8) m else [])

/-- A basis vector that is not zero. -/
def nonzero (F : List Face) (u : ℕ) : Bool :=
  bif Nat.blt u 64 then Nat.blt (Nat.div u 8) 7 && Nat.blt (Nat.mod u 8) 7 && !Nat.beq (Nat.div u 8) (Nat.mod u 8) else Nat.blt (Nat.sub u 64) F.length

/-- The difference of two different vertices. -/
def isEdge (F : List Face) (u : ℕ) : Bool := Nat.blt u 64 && nonzero F u

/-- Names of `⟪u, v⟫` for basis vectors in order. -/
def dotSorted (F : List Face) (u v : ℕ) : List Name :=
  bif Nat.beq u v && nonzero F u then [(1, .one)]
  else bif isEdge F u && !Nat.blt v 64 then dotEdgeNormal F (Nat.div u 8) (Nat.mod u 8) (Nat.sub v 64)
  else [(1, .dot u v)]

/-- Names of `⟪u, v⟫`. -/
def dotNames (F : List Face) (u v : ℕ) : List Name := bif Nat.ble u v then dotSorted F u v else dotSorted F v u

/-! ### Determinants -/

/-- Three points in order, and the sign of the permutation. -/
def sort3 (s : SignType) (p q r : ℕ) : SignType × ℕ × ℕ × ℕ :=
  bif Nat.blt p q then bif Nat.blt q r then (s, p, q, r) else bif Nat.blt p r then (-s, p, r, q) else (s, r, p, q)
  else bif Nat.blt p r then (-s, q, p, r) else bif Nat.blt q r then (s, q, r, p) else (-s, r, q, p)

/-- The cross product of two edges with a common vertex is, up to a sign, `(x p - x q) × (x p - x r)`. -/
def corner (a b c d : ℕ) : Option (SignType × ℕ × ℕ × ℕ) :=
  bif Nat.beq a c then some (sort3 1 a b d)
  else bif Nat.beq b d then some (sort3 1 b a c)
  else bif Nat.beq a d then some (sort3 (-1) a b c)
  else bif Nat.beq b c then some (sort3 (-1) b a d)
  else none

/-- Names of `det (x p - x q, x p - x r, x p - x s)` where the points are in order. -/
def bracketSorted (F : List Face) (p q r s : ℕ) : List Name :=
  let side (sgn : SignType) (p q r s : ℕ) : Option Name :=
    first (fun t => bif (face F t).has p && (face F t).has q && (face F t).has r then
      some (bif (face F t).has s then 0 else sgn * (face F t).turn p q r, .one) else none) F.length
  match side 1 p q r s, side (-1) p q s r, side 1 p r s q, side (-1) q r s p with
  | some n, _, _, _ | none, some n, _, _ | none, none, some n, _ | none, none, none, some n => [n]
  | none, none, none, none => [(1, .det (edge p q) (edge p r) (edge p s))]

/-- The same if only `p`, `q` and `r` are in order. -/
def bracketNames (F : List Face) (p q r s : ℕ) : List Name :=
  bif Nat.blt s p then scale (-1) (bracketSorted F s p q r)
  else bif Nat.blt s q then bracketSorted F p s q r
  else bif Nat.blt s r then scale (-1) (bracketSorted F p q s r)
  else bracketSorted F p q r s

/-- The name of `s det (x a - x b, x c - x d, N)` for four points of the face `t` with the normal `N`. The face can determine the sign. -/
def detInFace (F : List Face) (s : SignType) (a b c d t : ℕ) : Name :=
  match minus ((face F t).turn a b d) ((face F t).turn a b c) with
  | some r => (s * r, .one)
  | none => detName s (edge a b) (edge c d) (Nat.add 64 t)

/-- Names of `det (x p - x q, x p - x r, x c - x d)`, if the edge `c d` is opposite to a side of the triangle in a quadrilateral. -/
def oppositeSides (F : List Face) (p q r c d : ℕ) : List Name :=
  let side (sgn : SignType) (a b o : ℕ) : Option Name :=
    first (fun t => bif (face F t).has a && (face F t).has b && (face F t).has c && (face F t).has d && !(face F t).has o then
      some (detInFace F sgn a b c d t) else none) F.length
  match side (-1) p q r, side 1 p r q, side (-1) q r p with
  | some n, _, _ | none, some n, _ | none, none, some n => [n]
  | none, none, none => []

/-- Names of `det (x p - x q, x p - x r, x c - x d)`, where `p`, `q` and `r` are in order. -/
def triangleNames (F : List Face) (p q r c d : ℕ) : List Name :=
  bif Nat.beq c p || Nat.beq c q || Nat.beq c r then bracketNames F p q r d
  else bif Nat.beq d p || Nat.beq d q || Nat.beq d r then scale (-1) (bracketNames F p q r c)
  else (1, .det (edge p q) (edge p r) (edge c d)) :: oppositeSides F p q r c d

/-- The rule for the determinant of three basis vectors in any cyclic order. -/
def rotate {α : Type} (f : ℕ → ℕ → ℕ → Option α) (u v w : ℕ) : Option α :=
  match f u v w with
  | some a => some a
  | none => match f v w u with
    | some a => some a
    | none => f w u v

/-- Names of `det (u, v, w)`. -/
def detNames (F : List Face) (u v w : ℕ) : List Name :=
  bif Nat.beq u v || Nat.beq v w || Nat.beq w u then [(0, .one)]
  else match rotate (fun u v w => (dir F u v).map fun (s, e) => (s, e, w)) u v w with
    | some (s, e, w) => scale s (dotNames F e w)
    | none =>
      match rotate (fun u v w => bif isEdge F u && isEdge F v && isEdge F w then
          (corner (Nat.div u 8) (Nat.mod u 8) (Nat.div v 8) (Nat.mod v 8)).map fun (s, p, q, r) => (s, p, q, r, w) else none) u v w with
      | some (s, p, q, r, w) => scale s (triangleNames F p q r (Nat.div w 8) (Nat.mod w 8))
      | none => match sort3 1 u v w with | (s, a, b, c) => [(s, .det a b c)]

/-! ### Inner products of cross products -/

/-- The forced sign of an inner product. -/
def dotSign (F : List Face) (u v : ℕ) : Option SignType :=
  match dotNames F u v with
  | (s, .one) :: _ => some s
  | _ => none

/-- Names of the product `⟪a, c⟫ ⟪b, d⟫`, if there are any. -/
def productNames (F : List Face) (a b c d : ℕ) : List Name :=
  match dotSign F a c with
  | some s => scale s (dotNames F b d)
  | none => match dotSign F b d with
    | some s => scale s (dotNames F a c)
    | none => []

/-- The two vectors are not parallel, by the simplest reasons. -/
def independent (F : List Face) (u v : ℕ) : Bool :=
  bif Nat.blt v 64 then false
  else bif Nat.blt u 64 then (face F (Nat.sub v 64)).has (Nat.div u 8) && (face F (Nat.sub v 64)).has (Nat.mod u 8) && nonzero F u && nonzero F v
  else force (Nat.land (face F (Nat.sub u 64)).mask (face F (Nat.sub v 64)).mask) fun P => force (Nat.log2 P) fun a =>
    force (Nat.log2 (Nat.sub (face F (Nat.sub u 64)).mask P)) fun b =>
      (face F (Nat.sub u 64)).has a && (face F (Nat.sub v 64)).has a && (face F (Nat.sub u 64)).has b && !(face F (Nat.sub v 64)).has b && nonzero F u

/-- The key of `⟪u × v, w × z⟫`. -/
def wedgeName (u v w z : ℕ) : Name :=
  match sort2 1 u v with
  | (s, a, b) => match sort2 s w z with
    | (s, c, d) => bif Nat.blt a c || Nat.beq a c && Nat.ble b d then (s, .wedge a b c d) else (s, .wedge c d a b)
where
  /-- Two vectors in order, and the sign of the permutation. -/
  sort2 (s : SignType) (u v : ℕ) : SignType × ℕ × ℕ := bif Nat.blt u v then (s, u, v) else (-s, v, u)

/-- Names of `⟪a × b, c × d⟫`. -/
def wedgeNames (F : List Face) (a b c d : ℕ) : List Name :=
  bif Nat.beq a b || Nat.beq c d then [(0, .one)]
  else match dir F a b with
  | some (s, e) => scale s (detNames F e c d)
  | none => match dir F c d with
    | some (s, e) => scale s (detNames F a b e)
    | none =>
      bif Nat.beq a c && Nat.beq b d && independent F a b then [(1, .one)]
      else match dotSign F a d, dotSign F b c with
        | some 0, _ | _, some 0 => wedgeName a b c d :: productNames F a b c d
        | _, _ => match dotSign F a c, dotSign F b d with
          | some 0, _ | _, some 0 => wedgeName a b c d :: scale (-1) (productNames F a b d c)
          | _, _ => [wedgeName a b c d]

end Minimality.SignCore
