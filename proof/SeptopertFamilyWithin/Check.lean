module

public import MinimalityExtra.FamilyCubeCheck

/-!
# A checker for the size of the neighborhoods

The solids are the members of the family of the Septopert whose parameters lie in a box.  The claim is that every mirror-odd displacement that moves no vertex
by more than 800 units opens every solid of the box, and that a rigid motion can follow with room for all terms of higher order.

A displacement `y` is given by six numbers.  A tree cuts the half space `0 ≤ y₀` into cones, whose extreme rays the checker computes by double description.
Each leaf has a *rule*: a view, how it catches the vertices, and a linear map that gives the rigid motion for each displacement.  The map can depend on the
parameters, as an affine function.  So the velocity of a corner of the shadow to the inside of a side is, for each side, a linear form in `y` whose
coefficients are polynomials of degree 3 in the parameters.  The terms of higher order are at most `κ |y|₁`, with a number `κ` for each side.  Both sides are
linear on the cone, so it is enough to compare them on its rays.

This program is for `decide +kernel`.  The kernel computes with natural numbers of any size at almost the same cost, but every step of a program costs some
microseconds.  So a polynomial is one number: its Bernstein coefficients are the digits.  Then sums and products of polynomials are sums and products of
numbers.  A second base puts all sides of the shadow into one number.  A polynomial is positive on the box if its Bernstein coefficients are, and one
operation on binary digits tests them all.  Signed numbers are differences of two natural numbers (`Df`).

This file has only definitions.  The proof that the test is correct is in `Sound.lean`.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-- `fN n k = k n`. But the kernel computes the number `n` first, and not again at every place where `k` uses it. -/
def fN {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | .succ n => k (.succ n)

/-! ## Cones -/

/-- An extreme ray of a cone. The digits of `p` in the base `2 ^ 192`, with `2 ^ 60` subtracted, are its six coordinates and minus their sum. The sum of the
absolute values of the coordinates is at most `s`, and the binary digits of `n` say which rows do not vanish on the ray. -/
structure Ra where
  (p s n : Nat)

/-- A ray, the absolute value `x` of a form at the ray, and the digit `e` that belongs to the ray. -/
structure An where
  (r : Ra) (x e : Nat)

/-- For all rays of a cone: `m` has the digits `n` of the rays, `o` has the digits 1, and `h` has the digits `2 ^ d`, where `d` is the number of
rows. The base is `2 ^ (d + 1)`, and `t` is `d + 1` times the number of rays. -/
structure Ds where
  (m o h t : Nat)

/-- Sort the rays by the sign of a form into `P`, `N` and `Z`. The digits of `a` are the coefficients of the form, with `2 ^ 15` added, in reverse order; so
the middle digit of the product with a ray is the value of the form plus `y`. Here `t` is the position of the next digit of `m`. -/
def scan (a y d : Nat) : List Ra → Nat → Nat → Nat → List An → List An → List An →
    (Ds → List An → List An → List An → Bool) → Bool
  | [], t, m, o, P, N, Z, k => k ⟨m, o, o.shiftLeft d, t⟩ P N Z
  | r :: R, t, m, o, P, N, Z, k =>
    fN (((r.p.mul a).shiftRight 1152).mod (2 ^ 192)) fun X => fN (t.add d) fun e => fN (e.add 1) fun q =>
    match X.sub y with
    | .succ x => scan a y d R q (m.add (r.n.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) (⟨r, .succ x, e⟩ :: P) N Z k
    | 0 => match y.sub X with
      | .succ x => scan a y d R q (m.add (r.n.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) P (⟨r, .succ x, e⟩ :: N) Z k
      | 0 => scan a y d R q (m.add (r.n.shiftLeft t)) (o.add (Nat.shiftLeft 1 t)) P N (⟨r, 0, e⟩ :: Z) k

/-- The digits `n`, `2 ^ e` and 1 for the rays of a list. -/
structure Sp where
  (n e o : Nat)

/-- Add the digits for a list; the base is `2 ^ b`, and `t` is the position of the next digit. -/
def spread (b : Nat) : List An → Nat → Sp → (Nat → Sp → Bool) → Bool
  | [], t, S, k => k t S
  | i :: L, t, S, k => fN (t.add b) fun q =>
    spread b L q ⟨S.n.add (i.r.n.shiftLeft t), S.e.add (Nat.shiftLeft 1 (i.e.add t)), S.o.add (Nat.shiftLeft 1 t)⟩ k

/-- `u` has digits `v < 2 ^ d` in the base `2 ^ (D.t + 1)`, and `o` has the digits 1. The result has the digits `E`, where `E` is the sum of the numbers
`2 ^ e` of all rays whose nonzero rows are all in `v`. -/
def Ds.find (D : Ds) (o u : Nat) : Nat :=
  Nat.land ((D.h.mul o).sub ((Nat.lor (D.m.mul o) (u.mul D.o)).sub (u.mul D.o))) (D.h.mul o)

/-- No ray lies in the smallest face of another one. -/
def irr (D : Ds) (S : Sp) : Bool := (D.find S.o S.n).beq S.e

/-- `2 ^ 60` in all digits. -/
def off : Nat := 70526891853356034531603979043031594940743371757357833919430573582070323345749498214494528069103957481899364700434505833585897059106104129928155768589712967353743594003177991108716256259584582548009876496810244509317448458202089313040953309647740090301254302856612622956408651575950324603844840820967422687943764582568344776613966842246668960058192664276028989898752

/-- `2 ^ 62 - 1` in all digits. -/
def top : Nat := 282107567413424138065243588679279310290941093310225608868586480584840494332792849973047014481243518223422719675269175315170148722024038014192858816604114143682686681554064071603558130454015160171377836096302600106222311135314197995046864593873633144410434018940996714773844310036627599935616941759315750344716806135456208545923411765631914279758073904399989008760831

/-- The greatest common divisor of `g` and the numbers `d - o` for the digits `d` of `p`; the first argument is the number of digits. -/
def content (o : Nat) : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | .succ n, p, g => fN (p.mod (2 ^ 192)) fun d => fN (p.shiftRight 192) fun p => content o n p (g.gcd ((d.sub o).add (o.sub d)))

/-- The ray in the direction `y i + x j`, divided by the greatest common divisor of its coordinates. (It is tested that the division is exact.) -/
def mk (x y : Nat) (i j : Ra) (n : Nat) (k : Ra → Bool) : Bool :=
  fN ((y.mul i.p).add (x.mul j.p)) fun q => fN (content ((x.add y).mul (2 ^ 60)) 6 q 0) fun g =>
  fN ((q.add (g.mul off)).sub ((x.add y).mul off) |>.div g) fun p =>
  fN ((y.mul i.s).add (x.mul j.s)) fun s =>
  ((g.mul p).add ((x.add y).mul off)).beq (q.add (g.mul off)) && (p.lor top).beq top &&
    Nat.ble s (2 ^ 180) && Nat.ble 1 g && Nat.ble g (2 ^ 120) &&
  fN (s.div g) fun s => fN (n.mul 2) fun n => k ⟨p, s, n⟩

def drop : Nat → List An → List An
  | 0, L => L
  | .succ _, [] => []
  | .succ n, _ :: L => drop n L

/-- The new rays between `i` and rays of `L`. The digits of `W` in the base `2 ^ b`, from the position `t` on, are not 0 for the rays in question. Here
`x` is a large power of 2, and `c = 2 ^ b - 1`. (`v` is the number of the digits 0 at the position `t`; a wrong `v` would not be accepted.) The first list
bounds the number of steps. -/
def emit (i : An) (W b c x : Nat) : List An → List An → Nat → List Ra → (List Ra → Bool) → Bool
  | [], _, t, A, k => (W.shiftRight t).beq 0 && k A
  | _ :: F, L, t, A, k => match (W.shiftRight t).beq 0 with
    | true => k A
    | false =>
      fN (((((((W.shiftRight t).gcd x).mul 2).shiftRight b).sub 1).div c).mod c) fun v => fN (b.mul v) fun q =>
      ((W.shiftRight t).mod (Nat.shiftLeft 1 q)).beq 0 &&
      match drop v L with
      | [] => false
      | ⟨r, y, _⟩ :: L => fN ((t.add q).add b) fun t =>
        mk i.x y i.r r (Nat.lor i.r.n r.n) fun r => emit i W b c x F L t (r :: A) k

/-- The new rays: one for each pair in `P` and `N` such that no third ray lies in the smallest face of both. -/
def news (D : Ds) (N : List An) (S : Sp) (b c x : Nat) : List An → List Ra → (List Ra → Bool) → Bool
  | [], A, k => k A
  | i :: P, A, k =>
    emit i (Nat.land ((S.o.shiftLeft D.t).sub
        (Nat.xor (D.find S.o (Nat.lor S.n (i.r.n.mul S.o))) ((S.o.shiftLeft i.e).add S.e))) (S.o.shiftLeft D.t))
      b c x N N 0 A fun A => news D N S b c x P A k

/-- Put the rays in front of `A`; the new row vanishes on them if `t = 0`. -/
def push (t : Nat) : List An → List Ra → (List Ra → Bool) → Bool
  | [], A, k => k A
  | ⟨⟨p, s, n⟩, _, _⟩ :: L, A, k => fN ((n.mul 2).add t) fun n => push t L (⟨p, s, n⟩ :: A) k

/-- Decode a form: six numbers with 16 binary digits. -/
def form (D : Nat) (k : Nat → Nat → Bool) : Bool :=
  fN (D.mod 65536) fun a => fN ((D.shiftRight 16).mod 65536) fun b => fN ((D.shiftRight 32).mod 65536) fun c =>
  fN ((D.shiftRight 48).mod 65536) fun d => fN ((D.shiftRight 64).mod 65536) fun e => fN ((D.shiftRight 80).mod 65536) fun f =>
  fN ((((((a.shiftLeft 1152).add (b.shiftLeft 960)).add (c.shiftLeft 768)).add (d.shiftLeft 576)).add (e.shiftLeft 384)).add (f.shiftLeft 192) |>.add 32768)
    fun α => fN ((((((a.add b).add c).add d).add e).add f |>.add 32768).mul 1152921504606846976) fun y => k α y

/-- Cut the cone with `d` rows and the rays `R` at the hyperplane of the form `D`. The test is `s` for the part where the form is `≤ 0`, and `t` for the
other part. -/
def cut (D d : Nat) (R : List Ra) (s t : List Ra → Bool) : Bool :=
  form D fun a y => scan a y d R 0 0 0 [] [] [] fun D P N Z =>
    fN (D.t.add 1) fun b => spread b N 0 ⟨0, 0, 0⟩ fun q S => spread b P q S fun q' S' => spread b Z q' S' fun _ S' =>
    irr D S' && news D N S b ((Nat.shiftLeft 1 b).sub 1) (Nat.shiftLeft 1 q) P [] fun A =>
      (push 1 N A fun A => push 0 Z A s) && (push 1 P A fun A => push 0 Z A t)

/-! ## Signed numbers -/

/-- The difference of two numbers. -/
structure Df where
  (p m : Nat)

namespace Df
def zero : Df := ⟨0, 0⟩
def add (u v : Df) : Df := ⟨u.p.add v.p, u.m.add v.m⟩
def neg (u : Df) : Df := ⟨u.m, u.p⟩
def mul (u v : Df) : Df := ⟨(u.p.mul v.p).add (u.m.mul v.m), (u.p.mul v.m).add (u.m.mul v.p)⟩
/-- The absolute value. -/
def abs (u : Df) : Nat := fN u.p fun p => fN u.m fun m => (p.sub m).add (m.sub p)
/-- The square. -/
def sq (u : Df) : Nat := fN u.abs fun a => a.mul a
def ofInt (n : Int) : Df := ⟨n.toNat, (-n).toNat⟩
end Df

/-- `fD u k = k u`, but the numbers are computed first. -/
def fD {α : Type} (u : Df) (k : Df → α) : α := fN u.p fun p => fN u.m fun m => k ⟨p, m⟩

/-- Three signed numbers. -/
structure D3 where
  (x y z : Df)

def fD3 {α : Type} (u : D3) (k : D3 → α) : α := fD u.x fun x => fD u.y fun y => fD u.z fun z => k ⟨x, y, z⟩

namespace D3
def zero : D3 := ⟨.zero, .zero, .zero⟩
def add (u v : D3) : D3 := ⟨u.x.add v.x, u.y.add v.y, u.z.add v.z⟩
def sub (u v : D3) : D3 := ⟨u.x.add v.x.neg, u.y.add v.y.neg, u.z.add v.z.neg⟩
def neg (u : D3) : D3 := ⟨u.x.neg, u.y.neg, u.z.neg⟩
def smul (a : Df) (u : D3) : D3 := ⟨a.mul u.x, a.mul u.y, a.mul u.z⟩
def dot (u v : D3) : Df := ((u.x.mul v.x).add (u.y.mul v.y)).add (u.z.mul v.z)
def cross (u v : D3) : D3 :=
  ⟨(u.y.mul v.z).add (u.z.mul v.y).neg, (u.z.mul v.x).add (u.x.mul v.z).neg, (u.x.mul v.y).add (u.y.mul v.x).neg⟩
/-- The sum of the squares. -/
def sq (u : D3) : Nat := (u.x.sq.add u.y.sq).add u.z.sq
end D3

/-- A number whose square is at least `n`: three steps of Newton's method. The result is less than 1.001 times the root, plus 2. -/
def rootUp (n : Nat) : Nat :=
  let next (g : Nat) : Nat := ((g.add (n.div g)).div 2).add 1
  fN (next (Nat.pow 2 ((n.log2.div 2).add 1))) fun g => fN (next g) next

/-! ## Polynomials on a box

The parameters are `t₀`, `t₁`, `t₂` with `|tᵢ| ≤ 1`.  Let `p = (1 + t) / 2` and `m = (1 - t) / 2`.  The polynomial `Σ c p₀ⁱ m₀ⁿ⁻ⁱ p₁ʲ m₁ⁿ⁻ʲ p₂ᵏ m₂ⁿ⁻ᵏ` of
degree `n` is the number `Σ c Bⁱ B⁴ʲ B¹⁶ᵏ` with `B = 2 ^ 176`.  So the product of two polynomials is the product of their numbers, as long as the degree is at
most 3.  The polynomials for the sides of the shadow are put together in the base `B⁶⁴ = 2 ^ 11264`. -/

/-- An affine function of the parameters: a constant and three coefficients. -/
structure Af where
  (c x y z : Df)

/-- The polynomials 1, `t₀`, `t₁` and `t₂`, of degree 1. -/
structure Bas where
  (o x y z : Df)

def bas : Bas := ⟨⟨((2 ^ 176 + 1) * (2 ^ 704 + 1)) * (2 ^ 2816 + 1), 0⟩, ⟨2 ^ 176 * ((2 ^ 704 + 1) * (2 ^ 2816 + 1)), (2 ^ 704 + 1) * (2 ^ 2816 + 1)⟩,
  ⟨2 ^ 704 * ((2 ^ 176 + 1) * (2 ^ 2816 + 1)), (2 ^ 176 + 1) * (2 ^ 2816 + 1)⟩, ⟨2 ^ 2816 * ((2 ^ 176 + 1) * (2 ^ 704 + 1)), (2 ^ 176 + 1) * (2 ^ 704 + 1)⟩⟩

/-- The number of an affine function. -/
def Af.pack (B : Bas) (u : Af) : Df := (((u.c.mul B.o).add (u.x.mul B.x)).add (u.y.mul B.y)).add (u.z.mul B.z)

/-! ## Boxes of solids -/

/-- The parameters in `[c - h, c + h]`. -/
structure Box where
  (c h : I3)

/-- The solids of a box. -/
def Box.mem (b : Box) : Mem where
  a := ⟨-94063800 + 17512 * b.c.x, 17512 * b.h.x, 0, 0⟩
  b := ⟨32765100 + 1029 * b.c.x + 15463 * b.c.y, 1029 * b.h.x, 15463 * b.h.y, 0⟩
  c := ⟨70396800 + 9724 * b.c.x - 14470 * b.c.y + 13044 * b.c.z, 9724 * b.h.x, -(14470 * b.h.y), 13044 * b.h.z⟩
  d := ⟨4778800 - 5437 * b.c.x - 7481 * b.c.y - 14137 * b.c.z, -(5437 * b.h.x), -(7481 * b.h.y), -(14137 * b.h.z)⟩
  h := ⟨-51420700 - 18421 * b.c.x - 1495 * b.c.y + 15230 * b.c.z, -(18421 * b.h.x), -(1495 * b.h.y), 15230 * b.h.z⟩

/-- Half of a box: the upper half for the coordinate `i`, or the lower one (a little more if the side is odd). -/
def Box.half (b : Box) (i : Nat) (up : Bool) : Box :=
  let s (c h : Int) : Int := match up with
    | true => c + h / 2
    | false => c - h / 2
  let r (h : Int) : Int := (h + 1) / 2
  match i with
  | 0 => ⟨⟨s b.c.x b.h.x, b.c.y, b.c.z⟩, ⟨r b.h.x, b.h.y, b.h.z⟩⟩
  | 1 => ⟨⟨b.c.x, s b.c.y b.h.y, b.c.z⟩, ⟨b.h.x, r b.h.y, b.h.z⟩⟩
  | _ => ⟨⟨b.c.x, b.c.y, s b.c.z b.h.z⟩, ⟨b.h.x, b.h.y, r b.h.z⟩⟩

/-- A vertex: its coordinates in the center of the box, and as polynomials. -/
structure Vx where
  (c p : D3)

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: L, .succ n => nth d L n

/-- The bounds of `rule` hold for the vertices `(u, v, v)`. -/
def small (u v : L4) : Bool :=
  let r (u : L4) : Nat := (u.q.natAbs.add u.r.natAbs).add u.s.natAbs
  fN (r u) fun a => fN (r v) fun b => fN (u.p.natAbs.add a) fun c => fN (v.p.natAbs.add b) fun d =>
  Nat.ble ((a.mul a).add ((b.mul b).mul 2)) (2300000 ^ 2) && Nat.ble ((c.mul c).add ((d.mul d).mul 2)) (140000000 ^ 2)

/-- The vertices of the solids. -/
def verts (B : Bas) (M : Mem) (k : List Vx → Bool) : Bool :=
  let num (u : L4) (k : Df → Df → Bool) : Bool := fD (.ofInt u.p) fun c => fD (Af.pack B ⟨c, .ofInt u.q, .ofInt u.r, .ofInt u.s⟩) fun p => k c p
  small M.a M.b && small M.c M.d && small M.h M.h && num M.a fun a a' => num M.b fun b b' => num M.c fun c c' => num M.d fun d d' => num M.h fun h h' =>
  k [⟨⟨a, b, b⟩, ⟨a', b', b'⟩⟩, ⟨⟨b, a, b⟩, ⟨b', a', b'⟩⟩, ⟨⟨b, b, a⟩, ⟨b', b', a'⟩⟩, ⟨⟨c, d, d⟩, ⟨c', d', d'⟩⟩, ⟨⟨d, c, d⟩, ⟨d', c', d'⟩⟩,
    ⟨⟨d, d, c⟩, ⟨d', d', c'⟩⟩, ⟨⟨h, h, h⟩, ⟨h', h', h'⟩⟩]

def vx (V : List Vx) (i : Nat) : Vx := nth ⟨.zero, .zero⟩ V i

/-! ## Outlines -/

/-- How a vertex is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners `a`, `b`. -/
inductive KHold
  | inner (a b d : Nat)
  | corner (a b : Nat)

/-- The vertex `c` and the side from `a` to `b`. -/
structure Tr where
  (c a b : Nat)

/-- The triangles that must have the right orientation, for the vertices `c`, `c + 1`, .. -/
def lefts : List KHold → Nat → List Tr
  | [], _ => []
  | .inner a b d :: H, c => ⟨d, a, b⟩ :: ⟨c, a, b⟩ :: ⟨c, b, d⟩ :: ⟨c, d, a⟩ :: lefts H (.succ c)
  | .corner a b :: H, c => ⟨b, c, a⟩ :: lefts H (.succ c)

/-- The sides that bound the motions of the vertices. -/
def moves : List KHold → Nat → List Tr
  | [], _ => []
  | .inner .. :: H, c => moves H (.succ c)
  | .corner a b :: H, c => ⟨c, c, a⟩ :: ⟨c, b, c⟩ :: moves H (.succ c)

def KHold.ok : KHold → Bool
  | .inner a b d => a.blt 7 && b.blt 7 && d.blt 7
  | .corner a b => a.blt 7 && b.blt 7

/-- The outline catches seven vertices. -/
def outline (C : List KHold) : Bool := C.length.beq 7 && C.all KHold.ok

/-! ## Rules -/

/-- The linear map for one coordinate of the displacement: the angular velocity in units of `2 ^ -(27 + a)`, and the velocity in units of `2 ^ -a`. -/
structure Mo where
  (x y z u v w : Af)

/-- An affine function with a constant of `b` binary digits and coefficients of `d` binary digits, in units of `2 ^ g`. -/
def afAt (b d g D : Nat) (k : Af → Nat → Bool) : Bool :=
  let co (D : Nat) : Df := ⟨(D.mod (Nat.pow 2 d)).shiftLeft g, Nat.shiftLeft 1 ((d.sub 1).add g)⟩
  fD ⟨D.mod (Nat.pow 2 b), Nat.pow 2 (b.sub 1)⟩ fun c => fN (D.shiftRight b) fun D => fD (co D) fun x => fN (D.shiftRight d) fun D =>
  fD (co D) fun y => fN (D.shiftRight d) fun D => fD (co D) fun z => fN (D.shiftRight d) fun D => k ⟨c, x, y, z⟩ D

def Af.zero : Af := ⟨.zero, .zero, .zero, .zero⟩

/-- The map for one coordinate. One coordinate `j` of the velocity is 0, because the velocity in the direction of the view does not matter. -/
def moAt (j b d g D : Nat) (k : Mo → Nat → Bool) : Bool :=
  afAt b d g D fun x D => afAt b d g D fun y D => afAt b d g D fun z D => afAt b d g D fun u D => afAt b d g D fun v D =>
  match j with
  | 0 => k ⟨x, y, z, .zero, u, v⟩ D
  | 1 => k ⟨x, y, z, u, .zero, v⟩ D
  | _ => k ⟨x, y, z, u, v, .zero⟩ D

def mosAt (j b d g : Nat) : Nat → Nat → (List Mo → Bool) → Bool
  | 0, _, k => k []
  | .succ n, D, k => moAt j b d g D fun m D => mosAt j b d g n D fun L => k (m :: L)

/-- The displacement of the vertex `c`, for the coordinate `q`, if the unit vectors are `x`, `y`, `z`. -/
def move (x y z : D3) (c q : Nat) : D3 :=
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

/-- The sum of the squares of the four numbers of the map, for the constants and for the coefficients. -/
structure Sz where
  (o o' u' : Nat)

def Af.sq' (u : Af) : Nat := (u.x.sq.add u.y.sq).add u.z.sq

def sizes : List Mo → Sz
  | [] => ⟨0, 0, 0⟩
  | m :: L => match sizes L with
    | ⟨o, o', u'⟩ => ⟨((o.add m.x.c.sq).add m.y.c.sq).add m.z.c.sq, ((o'.add m.x.sq').add m.y.sq').add m.z.sq', ((u'.add m.u.sq').add m.v.sq').add m.w.sq'⟩

/-- For one coordinate of the displacement, in the center of the box: the angular velocity `o`, its product `g` with the view, and the velocity `t`, turned by
a right angle in the picture. -/
structure Tu where
  (o : D3) (g : Df) (t : D3)

/-- `s` is `2 ^ 27`. -/
def turns (w : D3) (s : Df) : List Mo → (List Tu → Bool) → Bool
  | [], k => k []
  | m :: L, k => fD3 ⟨m.x.c, m.y.c, m.z.c⟩ fun o => fD (w.dot o) fun g => fD3 (w.cross (.smul s ⟨m.u.c, m.v.c, m.w.c⟩)) fun t => turns w s L fun L => k (⟨o, g, t⟩ :: L)

/-- The sum of the squares of the velocities of the vertex `c`, in the picture; `h` is the product of its place `K` and the view. The products of the unit
vectors with the view are `x`, `y` and `z`. -/
def speed (x y z K : D3) (h : Df) (c : Nat) : List Tu → Nat → Nat
  | [], _ => 0
  | m :: L, q => fD3 (((D3.smul h m.o).add (.smul m.g.neg K)).add (m.t.add (move x y z c q))) fun u => fN u.sq fun n => n.add (speed x y z K h c L (.succ q))

/-- For each vertex, a bound for its velocity in the picture; `d` is the bound for the change of the velocities in the box. -/
def speeds (w x y z : D3) (d : Nat) (L : List Tu) : List Vx → Nat → (List Nat → Bool) → Bool
  | [], _, k => k []
  | v :: V, c, k => fD (w.dot v.c) fun h => fN (rootUp (speed x y z v.c h c L 0) |>.add d) fun n => speeds w x y z d L V (.succ c) fun S => k (n :: S)

def largest : List Nat → Nat
  | [] => 0
  | n :: L => fN (largest L) fun k => match n.ble k with
    | true => k
    | false => n

/-- The orientation of the triangles, with room for motions: `l` is a constant polynomial of degree 2. -/
def leftsOK (w : D3) (V : List Vx) (l h : Nat) : List Tr → Bool
  | [] => true
  | t :: L => fD3 (D3.sub (vx V t.b).p (vx V t.a).p) fun e => fD3 (w.cross e) fun n => fD (n.dot (D3.sub (vx V t.c).p (vx V t.a).p)) fun d =>
    Nat.ble (d.m.add l) d.p && (Nat.land (d.p.sub (d.m.add l)) h).beq 0 && leftsOK w V l h L

/-- For the sides: what the displacement, the angular velocity and the velocity contribute, and the bounds for the terms of higher order (times the polynomial
1), as numbers in the base `2 ^ 11264`.  The next digit has the place `2 ^ t`. -/
structure Sides where
  (a b c d e f : Df) (r n : D3) (κ t : Nat)

/-- `v` at the place `2 ^ t`. -/
def Df.at (v : Df) (t : Nat) : Df := ⟨v.p.shiftLeft t, v.m.shiftLeft t⟩
def D3.at (v : D3) (t : Nat) : D3 := ⟨v.x.at t, v.y.at t, v.z.at t⟩

/-- One more side, with the normal vector `n`, for a displacement of the vertex `c`. -/
def pushDis (n : D3) (S : Sides) (c : Nat) (k : Df → Df → Df → Df → Df → Df → Bool) : Bool :=
  let A (x y z : Df) : Bool := fD (S.a.add (x.at S.t)) fun a => fD (S.b.add (y.at S.t)) fun b => fD (S.c.add (z.at S.t)) fun c => k a b c S.d S.e S.f
  let B (x y z : Df) : Bool := fD (S.d.add (x.at S.t)) fun d => fD (S.e.add (y.at S.t)) fun e => fD (S.f.add (z.at S.t)) fun f => k S.a S.b S.c d e f
  match c with
  | 1 => A n.x n.y n.z
  | 2 => A n.x.neg n.z.neg n.y.neg
  | 4 => B n.x n.y n.z
  | 5 => B n.x.neg n.z.neg n.y.neg
  | _ => k S.a S.b S.c S.d S.e S.f

/-- `f` is the constant polynomial `2 ^ (27 + a)` of degree 2, `s` is `2 ^ 27` of degree 1, and `u` is 1 of degree 3.  The terms of higher order for the vertex
`c` at a side with the normal vector `n` are at most `|y|₁` times `x |n| + y Sᵢ + z`, where `i = c`; here `n` is taken in the center of the box. -/
def sides (w : D3) (V : List Vx) (f s : Df) (u x y z : Nat) (S : List Nat) : List Tr → (Sides → Bool) → Bool
  | [], k => k ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, 0, 0⟩
  | t :: L, k => sides w V f s u x y z S L fun R =>
    fN (((x.mul (rootUp (w.cross (D3.sub (vx V t.b).c (vx V t.a).c)).sq)).add (y.mul (nth 0 S t.c))).add z) fun κ => Nat.ble κ (2 ^ 80) &&
    fD3 (D3.sub (vx V t.b).p (vx V t.a).p) fun e => fD3 (w.cross e) fun n =>
    fD3 (R.r.add (((vx V t.c).p.cross n).at R.t)) fun r => fD3 (R.n.add ((D3.smul s n).at R.t)) fun m => fN (R.κ.add ((κ.mul u).shiftLeft R.t)) fun κ =>
    fD3 (D3.smul f n) fun n => pushDis n R t.c fun a b c d e f => fN (R.t.add 11264) fun t => k ⟨a, b, c, d, e, f, r, m, κ, t⟩

/-- What the leaves need to know of a rule: the binary digits `2 ^ 175` of all coefficients, the bounds for the terms of higher order, a large number `g` with
these digits, the velocities for the six coordinates of the displacement with `g` added, and `2 ^ 60` times the sum of these seven numbers. -/
structure Rows where
  (h κ g a b c d e f t : Nat)

/-- The number for one coordinate of the displacement. -/
def row (B : Bas) (g : Nat) (S : Sides) (d : Df) (m : Mo) (k : Nat → Bool) : Bool :=
  fD3 ⟨m.x.pack B, m.y.pack B, m.z.pack B⟩ fun x => fD3 ⟨m.u.pack B, m.v.pack B, m.w.pack B⟩ fun u =>
  fD ((d.add (x.dot S.r)).add (u.dot S.n)) fun r => Nat.ble r.m (r.p.add g) && fN ((r.p.add g).sub r.m) k

def rows (B : Bas) (h : Nat) (S : Sides) : List Mo → (Rows → Bool) → Bool
  | [m₀, m₁, m₂, m₃, m₄, m₅], k => fN (h.shiftRight 1) fun g =>
    row B g S S.a m₀ fun a => row B g S S.b m₁ fun b => row B g S S.c m₂ fun c => row B g S S.d m₃ fun d => row B g S S.e m₄ fun e => row B g S S.f m₅ fun f =>
    fN ((((((((a.add b).add c).add d).add e).add f).add g).mul (2 ^ 60))) fun t => k ⟨h, S.κ, g, a, b, c, d, e, f, t⟩
  | _, _ => false

/-- The binary digits `2 ^ 175` for `n` sides. -/
def marks (n : Nat) : Nat := ((((Nat.pow 2 (Nat.mul 11264 n)).sub 1).div (2 ^ 176 - 1)).mul (2 ^ 175))

/-- The test of a rule and its rows.  The number `D` has the outline (8 binary digits), the view (three times 15), the number `j` of `moAt` (2), and `a`, `b`, `d`
and `g` (4 each); the rest is for the maps.

In the picture, the vertices move by at most `s`.  A displacement of length 1 belongs to an angular velocity of at most `o / 2 ^ (27 + a)`, and to a velocity of
the vertex `i` in the picture of at most `Sᵢ / 2 ^ (27 + a)`, times the length of the view `w`.  This length is between 9950 and 10050.  All vertices are
closer to 0 than 140000000, and closer than 2300000 to their place in the center of the box. -/
def rule (B : Bas) (H : List (List KHold)) (V : List Vx) (D : Nat) (k : Rows → Bool) : Bool :=
  fN (D.shiftRight 71) fun E =>
  let C := nth [] H (D.mod 256)
  let co (i : Nat) : Df := ⟨(D.shiftRight i).mod 32768, 16384⟩
  fD3 ⟨co 8, co 23, co 38⟩ fun w =>
  fN (Nat.pow 2 (((D.shiftRight 55).mod 16).add 27)) fun N => fN ((D.shiftRight 63).mod 16) fun d => fN ((D.shiftRight 67).mod 16) fun g =>
  Nat.ble (d.add g) 17 && mosAt ((D.shiftRight 53).mod 4) ((D.shiftRight 59).mod 16) d g 6 E fun L =>
  match sizes L with
  | ⟨o, o', u'⟩ =>
    fN (rootUp (o'.mul 3)) fun o' => fN (rootUp o) fun o₀ => fN (o₀.add o') fun o => fN (rootUp (u'.mul 3)) fun u' =>
    fN ((((o'.mul 140000000).add (o₀.mul 2300000)).add (u'.mul (2 ^ 27))).mul 10050) fun d =>
    fD3 (w.cross ⟨⟨N, 0⟩, .zero, .zero⟩) fun x => fD3 (w.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) fun y => fD3 (w.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) fun z =>
    turns w ⟨2 ^ 27, 0⟩ L fun T => speeds w x y z d T V 0 fun S =>
    fN ((((largest S).mul 1200).div (N.mul 9950)).add 1608) fun s => fN (o.mul 803) fun x =>
    outline C && Nat.ble s (2 ^ 30) && Nat.ble (9950 ^ 2) w.sq && Nat.ble w.sq (10050 ^ 2) && Nat.ble (o.mul (2400 * 2048)) N &&
    leftsOK w V ((((s.mul (s.add 280000000)).mul (4 * 10050)).add 1).mul (B.o.p.mul B.o.p)) (marks 1) (lefts C 0) &&
    sides w V ⟨N.mul (B.o.p.mul B.o.p), 0⟩ ⟨Nat.mul (2 ^ 27) B.o.p, 0⟩ (B.o.p.mul (B.o.p.mul B.o.p)) x s
      (((x.mul 10050).mul (s.add 4600000)).add 1) S (moves C 0) fun S =>
    rows B (marks (moves C 0).length) S L k

def rules (B : Bas) (H : List (List KHold)) (V : List Vx) : List Nat → (List Rows → Bool) → Bool
  | [], k => k []
  | D :: L, k => rule B H V D fun R => rules B H V L fun L => k (R :: L)

/-! ## Leaves -/

/-- The digit `i` of `p`. -/
def dg (p i : Nat) : Nat := (p.shiftRight (Nat.mul 192 i)).mod (2 ^ 192)

/-- The rays open the solids: the velocities are at least `κ |y|₁`. -/
def leaf (R : Rows) : List Ra → Bool
  | [] => true
  | r :: L =>
    Nat.ble r.s (2 ^ 68) &&
    fN (((((((dg r.p 0).mul R.a).add ((dg r.p 1).mul R.b)).add ((dg r.p 2).mul R.c)).add ((dg r.p 3).mul R.d)).add ((dg r.p 4).mul R.e)).add
      ((dg r.p 5).mul R.f) |>.add ((dg r.p 6).mul R.g)) fun P => fN (R.t.add (R.κ.mul r.s)) fun N =>
    Nat.ble N P && (Nat.land (P.sub N) R.h).beq 0 && leaf R L

/-! ## Trees -/

/-- A decomposition of a cone and of a box.
* `l i`: the rule with the number `i` serves the cone.
* `c D s t`: `s` is for the part of the cone where the form `D` is `≤ 0`, and `t` for the part where it is `≥ 0`.
* `h i R s R' t`: `s` with the rules `R` is for the lower half of the box, for the coordinate `i`, and `t` with the rules `R'` for the upper half.
* `e`: no solid of the 49 cubes is in the box. -/
inductive KTree
  | l (i : Nat)
  | c (D : Nat) (s t : KTree)
  | h (i : Nat) (R : List Nat) (s : KTree) (R' : List Nat) (t : KTree)
  | e

/-- The box does not meet the cube with the center `c` and the half side 16, except at the boundary. -/
def Box.off (b : Box) (c : I3) : Bool :=
  decide (16 + b.h.x ≤ (c.x - b.c.x).natAbs) || decide (16 + b.h.y ≤ (c.y - b.c.y).natAbs) || decide (16 + b.h.z ≤ (c.z - b.c.z).natAbs)

/-- The test of a tree on the box `b` with the rules `Q`, and on the cone with the rays `R` and `d` rows. -/
def check (B : Bas) (H : List (List KHold)) : KTree → Box → List Rows → Nat → List Ra → Bool
  | .l i, _, Q, _, R => leaf (nth ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ Q i) R
  | .c D s t, b, Q, d, R => cut D d R (fun R => fN (d.add 1) fun d => check B H s b Q d R) (fun R => fN (d.add 1) fun d => check B H t b Q d R)
  | .h i L s L' t, b, _, d, R =>
    (verts B (b.half i false).mem fun V => rules B H V L fun Q => check B H s (b.half i false) Q d R) &&
    (verts B (b.half i true).mem fun V => rules B H V L' fun Q => check B H t (b.half i true) Q d R)
  | .e, b, _, _, _ => centres.all b.off

/-- The unit vector with the number `i`, or its negative, if the binary digit `i` of `s` is 0. -/
def unit (s i : Nat) : Ra :=
  match (s.div (2 ^ i)).mod 2 with
  | 0 => ⟨(off.sub (2 ^ (192 * i))).add (2 ^ 1152), 1, 2 ^ i⟩
  | _ => ⟨(off.add (2 ^ (192 * i))).sub (2 ^ 1152), 1, 2 ^ i⟩

/-- The rays of an orthant. The binary digits of `s` say which coordinates are nonnegative. -/
def orthant (s : Nat) : List Ra := [unit s 0, unit s 1, unit s 2, unit s 3, unit s 4, unit s 5]

/-- One tree for each of the orthants `s`, `s + 2`, .. (in all of them the first coordinate is nonnegative). -/
def orthants (B : Bas) (H : List (List KHold)) (b : Box) (Q : List Rows) : List KTree → Nat → Bool
  | [], _ => true
  | t :: L, s => check B H t b Q 6 (orthant s) && orthants B H b Q L (s.add 2)

/-- Go down in a tree: at each form of the list, to the part where it is `≥ 0` (`true`) or `≤ 0` (`false`).  The test is `k` for the cone at the end. -/
def innerCone (k : Nat → List Ra → Bool) : List (Nat × Bool) → Nat → List Ra → Bool
  | [], d, R => k d R
  | (D, false) :: P, d, R => cut D d R (fun R => fN (d.add 1) fun d => innerCone k P d R) fun _ => true
  | (D, true) :: P, d, R => cut D d R (fun _ => true) fun R => fN (d.add 1) fun d => innerCone k P d R

/-- The other parts at the same forms: they have the trees `T`. -/
def outerCones (k : KTree → Nat → List Ra → Bool) : List (Nat × Bool) → List KTree → Nat → List Ra → Bool
  | [], _, _, _ => true
  | (D, false) :: P, t :: T, d, R => cut D d R (fun R => fN (d.add 1) fun d => outerCones k P T d R) fun R => fN (d.add 1) fun d => k t d R
  | (D, true) :: P, t :: T, d, R => cut D d R (fun R => fN (d.add 1) fun d => k t d R) fun R => fN (d.add 1) fun d => outerCones k P T d R
  | _ :: _, [], _, _ => false

/-- The rules `R` with the outlines `H` pass their test for the box, and `k` is true for their rows. -/
def withRules (b : Box) (H : List (List KHold)) (R : List Nat) (k : Bas → List Rows → Bool) : Bool :=
  fD bas.o fun o => fD bas.x fun x => fD bas.y fun y => fD bas.z fun z =>
  verts ⟨o, x, y, z⟩ b.mem fun V => rules ⟨o, x, y, z⟩ H V R (k ⟨o, x, y, z⟩)

/-- `T` has trees for the `n` orthants `s`, `s + 2`, .. -/
def boxOK (b : Box) (s n : Nat) (H : List (List KHold)) (R : List Nat) (T : List KTree) : Bool :=
  T.length.beq n && withRules b H R fun B Q => orthants B H b Q T s

/-- `T` has one tree, for the part of the orthant `s` at the end of the way `P`. -/
def innerOK (b : Box) (s : Nat) (P : List (Nat × Bool)) (H : List (List KHold)) (R : List Nat) : List KTree → Bool
  | [t] => withRules b H R fun B Q => innerCone (check B H t b Q) P 6 (orthant s)
  | _ => false

/-- `T` has trees for the rest of the orthant `s`. -/
def outerOK (b : Box) (s : Nat) (P : List (Nat × Bool)) (H : List (List KHold)) (R : List Nat) (T : List KTree) : Bool :=
  withRules b H R fun B Q => outerCones (fun t => check B H t b Q) P T 6 (orthant s)

/-- The orthants 1, 3, .. up to `s - 2` have trees that pass the test.  A box has 32 orthants, so `Tested b 65` is the whole test. -/
inductive Tested (b : Box) : Nat → Prop
  | none : Tested b 1
  /-- One theorem for the next `n` orthants. -/
  | more {s n : Nat} : Tested b s → (∃ H R T, boxOK b s n H R T = true) → Tested b (s + 2 * n)
  /-- Three theorems for the next orthant: at the end of a way `P` the two halves of the box have their own trees. -/
  | split {s i : Nat} {P : List (Nat × Bool)} : Tested b s → (∃ H R T, outerOK b s P H R T = true) →
      (∃ H R T, innerOK (b.half i false) s P H R T = true) → (∃ H R T, innerOK (b.half i true) s P H R T = true) → Tested b (s + 2)

end NearSept.Within
