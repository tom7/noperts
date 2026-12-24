module

public import MinimalityExtra.FamilyCubeCheck

/-!
# A checker for cubes of solids that is fast in the kernel

This is a second version of the checker in `MinimalityExtra/FamilyCubeCheck.lean`, for the same claim: every mirror-odd displacement opens every solid of a cube.
That version is for a compiled program.  This one is for `decide +kernel`.  The kernel computes with natural numbers of any size at almost the same
cost, but every step of a program costs some microseconds, and integers are slow.  It remembers the values of all terms, in a table where two terms
with large numbers can only be told apart quickly if the numbers differ in the last 64 binary digits.  So:

* All numbers are natural numbers.  A signed number `x` is stored as `x + c` with a fixed `c`.
* Large powers of 2 are given by their exponents, and large numbers with many zeros at the end are not computed with `fN`: they stay part of a term
  that has other numbers in it.
* The rows that do not vanish on a ray are the binary digits of one number, and one more number holds these for all rays (`Ds.find`).
* All inequalities that a leaf claims for one ray are tested at once.  A polynomial of degree 2 in the three parameters is positive on the cube if its
  27 Bernstein coefficients are.  These coefficients, for all sides of the shadow, are the digits of one number in base `2 ^ 112`.

The solids have the coordinates `n₀, .., n₄` (`xn`), affine functions of the parameters.  All numbers in question are combinations of the
Bernstein coefficients of `nᵢ` and `nᵢ nⱼ`, which are computed once for each cube (`Packs`).

This file has only definitions.  The proof that the test is correct is in `Sound.lean`.
-/

@[expose] public section

namespace NearSept.Kernel

/-- `fN n k = k n`. But the kernel computes the number `n` first, and not again at every place where `k` uses it. -/
def fN (n : Nat) (k : Nat → Bool) : Bool :=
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

/-- The ray in the direction `y i + x j`, divided by `g`. (It is tested that the division is exact.) -/
def mk (x y : Nat) (i j : Ra) (n g : Nat) (k : Ra → Bool) : Bool :=
  fN ((((y.mul i.p).add (x.mul j.p)).add (g.mul off)).sub ((x.add y).mul off) |>.div g) fun p =>
  fN ((y.mul i.s).add (x.mul j.s)) fun s =>
  ((g.mul p).add ((x.add y).mul off)).beq (((y.mul i.p).add (x.mul j.p)).add (g.mul off)) && (p.lor top).beq top &&
    Nat.ble s (2 ^ 180) && Nat.ble 1 g && Nat.ble g (2 ^ 120) &&
  fN (s.div g) fun s => fN (n.mul 2) fun n => k ⟨p, s, n⟩

def drop : Nat → List An → List An
  | 0, L => L
  | .succ _, [] => []
  | .succ n, _ :: L => drop n L

/-- The new rays between `i` and rays of `L`. The digits of `W` in the base `2 ^ b`, from the position `t` on, are not 0 for the rays in question. Here
`x` is a large power of 2, and `c = 2 ^ b - 1`. (`v` is the number of the digits 0 at the position `t`; a wrong `v` would not be accepted.) The first list
bounds the number of steps. The numbers by which the rays are divided are in `G`: the number of binary digits (7 digits), and the number. -/
def emit (i : An) (W b c x : Nat) : List An → List An → Nat → List Ra → Nat → (List Ra → Nat → Bool) → Bool
  | [], _, t, A, G, k => (W.shiftRight t).beq 0 && k A G
  | _ :: F, L, t, A, G, k => match (W.shiftRight t).beq 0 with
    | true => k A G
    | false =>
      fN (((((((W.shiftRight t).gcd x).mul 2).shiftRight b).sub 1).div c).mod c) fun v => fN (b.mul v) fun q =>
      ((W.shiftRight t).mod (Nat.shiftLeft 1 q)).beq 0 &&
      match drop v L with
      | [] => false
      | ⟨r, y, _⟩ :: L => fN ((t.add q).add b) fun t => fN (G.mod 128) fun l =>
        mk i.x y i.r r (Nat.lor i.r.n r.n) ((G.shiftRight 7).mod (Nat.pow 2 l)) fun r => fN (G.shiftRight (l.add 7)) fun G =>
        emit i W b c x F L t (r :: A) G k

/-- The new rays: one for each pair in `P` and `N` such that no third ray lies in the smallest face of both. -/
def news (D : Ds) (N : List An) (S : Sp) (b c x : Nat) : List An → List Ra → Nat → (List Ra → Bool) → Bool
  | [], A, _, k => k A
  | i :: P, A, G, k =>
    emit i (Nat.land ((S.o.shiftLeft D.t).sub
        (Nat.xor (D.find S.o (Nat.lor S.n (i.r.n.mul S.o))) ((S.o.shiftLeft i.e).add S.e))) (S.o.shiftLeft D.t))
      b c x N N 0 A G fun A G => news D N S b c x P A G k

/-- Put the rays in front of `A`; the new row vanishes on them if `t = 0`. -/
def push (t : Nat) : List An → List Ra → (List Ra → Bool) → Bool
  | [], A, k => k A
  | ⟨⟨p, s, n⟩, _, _⟩ :: L, A, k => fN ((n.mul 2).add t) fun n => push t L (⟨p, s, n⟩ :: A) k

/-- Decode a form: six numbers with 16 binary digits. The rest of `D` is for the new rays. -/
def form (D : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  fN (D.mod 65536) fun a => fN ((D.shiftRight 16).mod 65536) fun b => fN ((D.shiftRight 32).mod 65536) fun c =>
  fN ((D.shiftRight 48).mod 65536) fun d => fN ((D.shiftRight 64).mod 65536) fun e => fN ((D.shiftRight 80).mod 65536) fun f =>
  fN ((((((a.shiftLeft 1152).add (b.shiftLeft 960)).add (c.shiftLeft 768)).add (d.shiftLeft 576)).add (e.shiftLeft 384)).add (f.shiftLeft 192) |>.add 32768)
    fun α => fN ((((((a.add b).add c).add d).add e).add f |>.add 32768).mul 1152921504606846976) fun y => fN (D.shiftRight 96) fun G => k α y G

/-- Cut the cone with `d` rows and the rays `R` at the hyperplane of the form `D`. The test is `s` for the part where the form is `≤ 0`, and `t` for the
other part. -/
def cut (D d : Nat) (R : List Ra) (s t : List Ra → Bool) : Bool :=
  form D fun a y G => scan a y d R 0 0 0 [] [] [] fun D P N Z =>
    fN (D.t.add 1) fun b => spread b N 0 ⟨0, 0, 0⟩ fun q S => spread b P q S fun q' S' => spread b Z q' S' fun _ S' =>
    irr D S' && news D N S b ((Nat.shiftLeft 1 b).sub 1) (Nat.shiftLeft 1 q) P [] G fun A =>
      (push 1 N A fun A => push 0 Z A s) && (push 1 P A fun A => push 0 Z A t)

/-! ## Polynomials on the cube

`B = 2 ^ 112` is the base. -/

/-- Bernstein coefficients as digits, each with `2 ^ 55` added: `l` for the numbers `nᵢ`, `q` for the products `nᵢ nⱼ`. -/
structure Packs where
  (l : List Nat) (q : List (List Nat))

/-- The difference of two numbers. -/
structure Df where
  (p m : Nat)

def Df.zero : Df := ⟨0, 0⟩
def Df.add (u v : Df) : Df := ⟨u.p.add v.p, u.m.add v.m⟩
def Df.neg (u : Df) : Df := ⟨u.m, u.p⟩

/-- The number of the coordinate `k` of the vertex `v`. -/
def xn (v k : Nat) : Nat :=
  match v.blt 3 with
  | true => match v.beq k with
    | true => 0
    | false => 1
  | false => match v.blt 6 with
    | true => match (v.sub 3).beq k with
      | true => 2
      | false => 3
    | false => 4

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: L, .succ n => nth d L n

def Packs.lin (T : Packs) (v k : Nat) : Nat := nth 0 T.l (xn v k)
/-- The product of two coordinates. -/
def Packs.mul (T : Packs) (v k v' k' : Nat) : Nat := nth 0 (nth [] T.q (xn v k)) (xn v' k')

/-- The coordinate `j` of the edge from `a` to `b`. -/
def Packs.edge (T : Packs) (a b j : Nat) : Df := ⟨T.lin b j, T.lin a j⟩

/-- The factor of `wₖ` in the coordinate `j` of `w × (edge from a to b)`. -/
def Packs.nor (T : Packs) (a b j k : Nat) : Df :=
  match j, k with
  | 0, 1 => T.edge a b 2
  | 0, 2 => (T.edge a b 1).neg
  | 1, 2 => T.edge a b 0
  | 1, 0 => (T.edge a b 2).neg
  | 2, 0 => T.edge a b 1
  | 2, 1 => (T.edge a b 0).neg
  | _, _ => .zero

/-- The coordinate `j` of the edge from `a` to `b` times the coordinate `k` of `c`. -/
def Packs.ex (T : Packs) (c a b j k : Nat) : Df := ⟨T.mul b j c k, T.mul a j c k⟩

/-- The factor of `ωⱼ wₖ` in the inner product of `ω × c` and `w × (edge from a to b)`. -/
def Packs.rot (T : Packs) (c a b j k : Nat) : Df :=
  match j.beq k with
  | true => (((T.ex c a b 0 0).add (T.ex c a b 1 1)).add (T.ex c a b 2 2)).add (T.ex c a b j k).neg
  | false => (T.ex c a b j k).neg

/-- The factor of the coordinate `i` of the displacement times `wₖ`, in the inner product of the displacement of `c` and
`w × (edge from a to b)`. -/
def Packs.dis (T : Packs) (c a b i k : Nat) : Df :=
  match c, i with
  | 1, 0 => T.nor a b 0 k
  | 1, 1 => T.nor a b 1 k
  | 1, 2 => T.nor a b 2 k
  | 2, 0 => (T.nor a b 0 k).neg
  | 2, 1 => (T.nor a b 2 k).neg
  | 2, 2 => (T.nor a b 1 k).neg
  | 4, 3 => T.nor a b 0 k
  | 4, 4 => T.nor a b 1 k
  | 4, 5 => T.nor a b 2 k
  | 5, 3 => (T.nor a b 0 k).neg
  | 5, 4 => (T.nor a b 2 k).neg
  | 5, 5 => (T.nor a b 1 k).neg
  | _, _ => .zero

/-- The coordinate `j` of the edge from `a` to `b` times the coordinate `k` of the edge from `a` to `c`. -/
def Packs.ee (T : Packs) (a b c j k : Nat) : Df := ⟨(T.mul b j c k).add (T.mul a j a k), (T.mul b j a k).add (T.mul a j c k)⟩

/-- The factor of `wₖ` in the determinant of the edges from `a` to `b` and to `c`, and `w`. -/
def Packs.area (T : Packs) (a b c k : Nat) : Df :=
  match k with
  | 0 => (T.ee a b c 1 2).add (T.ee a b c 2 1).neg
  | 1 => (T.ee a b c 2 0).add (T.ee a b c 0 2).neg
  | _ => (T.ee a b c 0 1).add (T.ee a b c 1 0).neg

/-! ## Outlines -/

/-- How a vertex is caught: inside the triangle `a b d`, or as the corner of a triangle with the other corners `a`, `b`. -/
inductive KHold
  | inner (a b d : Nat)
  | corner (a b : Nat)

/-- `c` is to the left of the side from `a` to `b`, or the vertex `c` moves to the left of this side. -/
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

/-- Put the 27 digits for each of the triples together. -/
def gather (f : Tr → Df) : List Tr → Df
  | [] => .zero
  | t :: L =>
    let u := gather f L
    let v := f t
    ⟨(u.p.mul (2 ^ 3024)).add v.p, (u.m.mul (2 ^ 3024)).add v.m⟩

/-- The digits 1, for a number of triples. -/
def ones : List Tr → Nat
  | [] => 0
  | _ :: L => ((ones L).mul (2 ^ 3024)).add ((2 ^ 3024 - 1).div (2 ^ 112 - 1))

/-- The factors of `w₀ + 2¹⁵`, `w₁ + 2¹⁵`, `w₂ + 2¹⁵`, and a constant. All digits have `2 ^ 59` added. -/
structure Col where
  (x y z c : Nat)

def col' (o x y z : Nat) : Col := ⟨x, y, z, (o.mul (2 ^ 77)).sub (((x.add y).add z).mul 32768)⟩

/-- The column with the factors `f 0`, `f 1`, `f 2` of `w`; `o` are the digits 1. -/
def col (o : Nat) (f : Nat → Df)   : Col :=
  (col' o (((f 0).p.add (o.mul (2 ^ 59))).sub (f 0).m) (((f 1).p.add (o.mul (2 ^ 59))).sub (f 1).m) (((f 2).p.add (o.mul (2 ^ 59))).sub (f 2).m))

/-- What a leaf needs to know of the outline: the digits 1 and `2 ^ 111` for the sides, the columns for the displacement, for the angular velocity and
for the velocity, and the same for the triangles. -/
structure Tab where
  (o h : Nat) (a b c d e f p q r s t u : Col) (o' h' : Nat) (g : Col)

def tab (T : Packs) (H : List KHold) : Tab :=
  let M := moves H 0
  let L := lefts H 0
  let dis (i k : Nat) : Df := gather (fun t => T.dis t.c t.a t.b i k) M
  let rot (i k : Nat) : Df := gather (fun t => T.rot t.c t.a t.b i k) M
  let nor (i k : Nat) : Df := gather (fun t => T.nor t.a t.b i k) M
  ⟨ones M, (ones M).mul (2 ^ 111), col (ones M) (dis 0), col (ones M) (dis 1), col (ones M) (dis 2), col (ones M) (dis 3), col (ones M) (dis 4),
    col (ones M) (dis 5), col (ones M) (rot 0), col (ones M) (rot 1), col (ones M) (rot 2), col (ones M) (nor 0), col (ones M) (nor 1),
    col (ones M) (nor 2), ones L, (ones L).mul (2 ^ 111), col (ones L) (fun k => gather (fun t => T.area t.a t.b t.c k) L)⟩

/-! ## Leaves -/

/-- All digits of `P - N` are nonnegative. Here `h` has the digits `2 ^ 111`. -/
def nonneg (h P N : Nat) : Bool := N.ble P && (Nat.land (P.sub N) h).beq 0

/-- The column for the view `x - 2¹⁵, y - 2¹⁵, z - 2¹⁵`. -/
def Col.at (c : Col) (x y z : Nat) : Nat := (((c.x.mul x).add (c.y.mul y)).add (c.z.mul z)).add c.c

/-- The columns for a view, with the number `l` added to all digits. `v`, `w` and `t` are the sums of the columns for the displacement, the angular velocity
and the velocity. -/
structure Vw where
  (o h l a b c d e f p q r s t u v w x : Nat)

def view (o h l a b c d e f p q r s t u : Nat) : Vw :=
  ⟨o, h, l, a, b, c, d, e, f, p, q, r, s, t, u, ((((a.add b).add c).add d).add e).add f, (p.add q).add r, (s.add t).add u⟩

/-- The digit `i` of `p`. -/
def dg (p i : Nat) : Nat := (p.shiftRight (Nat.mul 192 i)).mod (2 ^ 192)

/-- The test for one ray and one motion, which is given by `k`, `e`, `g`, `b` and the numbers `p`, .., `u`. -/
def ray (V : Vw) (r : Ra) (k e g b p q m s t u : Nat) : Bool :=
  Nat.ble (k.mul r.s) (2 ^ 60) && Nat.ble (e.mul b) (2 ^ 33) && Nat.ble (g.mul b) (2 ^ 60) &&
  nonneg V.h
    ((((k.mul (((((((dg r.p 0).mul V.a).add ((dg r.p 1).mul V.b)).add ((dg r.p 2).mul V.c)).add ((dg r.p 3).mul V.d)).add
      ((dg r.p 4).mul V.e)).add ((dg r.p 5).mul V.f))).add
      (e.mul (((p.mul V.p).add (q.mul V.q)).add (m.mul V.r)))).add (g.mul (((s.mul V.s).add (t.mul V.t)).add (u.mul V.u)))).add
      ((V.l.mul ((k.mul (dg r.p 6)).add (((e.mul b).add (g.mul b)).mul 3))).mul V.o))
    ((((k.mul (V.v.mul 1152921504606846976)).add ((e.mul b).mul V.w)).add ((g.mul b).mul V.x)).add
      (((V.l.mul (((k.mul 1152921504606846976).add (e.mul ((p.add q).add m))).add (g.mul ((s.add t).add u)))).add 1).mul V.o))

/-- The digit `i` of `D` in the base `2 ^ b`. -/
def bt (D b i : Nat) : Nat := (D.shiftRight (b.mul i)).mod (Nat.pow 2 b)

/-- A motion for each ray. For a ray, `D` has the digits `k`, `e`, `g` (6 binary digits), `b` (5 digits), and six numbers with `b + 1` digits. The motion has
the angular velocity `2ᵉ (p - 2ᵇ), ..` and the velocity `2ᵍ (s - 2ᵇ), ..`; it is for the displacement times `2ᵏ`. -/
def rays (V : Vw) : List Ra → Nat → Bool
  | [], _ => true
  | r :: R, D =>
    fN ((D.shiftRight 18).mod 32) fun b => fN (D.shiftRight 23) fun E => fN (b.add 1) fun c =>
    ray V r (Nat.pow 2 (D.mod 64)) (Nat.pow 2 ((D.shiftRight 6).mod 64)) (Nat.pow 2 ((D.shiftRight 12).mod 64)) (Nat.pow 2 b)
      (bt E c 0) (bt E c 1) (bt E c 2) (bt E c 3) (bt E c 4) (bt E c 5) &&
    fN (E.shiftRight (c.mul 6)) fun D => rays V R D

/-- The outline catches seven vertices. -/
def seven : List KHold → Bool
  | [_, _, _, _, _, _, _] => true
  | _ => false

/-- The test of a leaf: `D` has the number of the outline (8 binary digits), the view (three times 16 digits) and the motions. -/
def leaf (T : Packs) (H : List (List KHold)) (D : Nat) (R : List Ra) : Bool :=
  seven (nth [] H (D.mod 256)) && match tab T (nth [] H (D.mod 256)) with
  | ⟨o, h, a, b, c, d, e, f, p, q, r, s, t, u, o', h', g⟩ =>
    fN (D.div 256) fun D => fN (D.mod 65536) fun x => fN (D.div 65536) fun D => fN (D.mod 65536) fun y => fN (D.div 65536) fun D =>
    fN (D.mod 65536) fun z => fN (D.div 65536) fun D =>
    fN ((((x.add y).add z).add 163840).mul (2 ^ 59)) fun l =>
    nonneg h' (g.at x y z) ((l.add 1).mul o') &&
    rays (view o h l (a.at x y z) (b.at x y z) (c.at x y z) (d.at x y z) (e.at x y z) (f.at x y z) (p.at x y z) (q.at x y z) (r.at x y z)
      (s.at x y z) (t.at x y z) (u.at x y z)) R D

/-! ## Trees -/

/-- A decomposition of a cone. `l`: one view serves the cone. `c D s t`: `s` is for the part where the form `D` is `≤ 0`, and `t` for the part where it is
`≥ 0`. `skip`: nothing is claimed about the cone. (So the parts of a large tree can be tested one by one.) -/
inductive KTree
  | l (D : Nat)
  | c (D : Nat) (s t : KTree)
  | skip

/-- The test of a tree on the cone with the rays `R` and `d` rows. -/
def check (T : Packs) (H : List (List KHold)) : KTree → Nat → List Ra → Bool
  | .l D, _, R => leaf T H D R
  | .skip, _, _ => true
  | .c D s t, d, R => cut D d R (fun R => fN (d.add 1) fun d => check T H s d R) (fun R => fN (d.add 1) fun d => check T H t d R)

/-- The unit vector with the number `i`, or its negative, if the binary digit `i` of `s` is 0. -/
def unit (s i : Nat) : Ra :=
  match (s.div (2 ^ i)).mod 2 with
  | 0 => ⟨(off.sub (2 ^ (192 * i))).add (2 ^ 1152), 1, 2 ^ i⟩
  | _ => ⟨(off.add (2 ^ (192 * i))).sub (2 ^ 1152), 1, 2 ^ i⟩

/-- The rays of an orthant. The binary digits of `s` say which coordinates are nonnegative. -/
def orthant (s : Nat) : List Ra := [unit s 0, unit s 1, unit s 2, unit s 3, unit s 4, unit s 5]

/-- One tree for each of the orthants `s`, `s + 2`, .. (in all of them the first coordinate is nonnegative). -/
def orthants (T : Packs) (H : List (List KHold)) : List KTree → Nat → Bool
  | [], _ => true
  | t :: L, s => check T H t 6 (orthant s) && orthants T H L (s.add 2)

/-! ## The cubes -/

/-- An affine function: `(p₀ - p₁) + (q₀ - q₁) t₀ + ..`. -/
structure Af where
  (p q r s : Df)

/-- The value at a vertex, an edge center, .. of the cube: `x`, `y`, `z` are `0`, `1`, `2` for `-1`, `0`, `1`. -/
def Df.sg (u : Df) (x : Nat) : Df :=
  match x with
  | 0 => u.neg
  | 1 => .zero
  | _ => u

def Af.at (u : Af) (x y z : Nat) : Df := ((u.p.add (u.q.sg x)).add (u.r.sg y)).add (u.s.sg z)

def Df.mul (u v : Df) : Df := ⟨(u.p.mul v.p).add (u.m.mul v.m), (u.p.mul v.m).add (u.m.mul v.p)⟩

/-- Minus the product, if `x` is `1`. -/
def Df.sq (u v : Df) (x : Nat) : Df :=
  match x with
  | 1 => (u.mul v).neg
  | _ => .zero

/-- A Bernstein coefficient of the product. -/
def Af.mul (u v : Af) (x y z : Nat) : Df := ((((u.at x y z).mul (v.at x y z)).add (u.q.sq v.q x)).add (u.r.sq v.r y)).add (u.s.sq v.s z)

/-- The indices of the 27 Bernstein coefficients. -/
def grid : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2),
   (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2),
   (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)]

/-- The Bernstein coefficients as digits, with `2 ^ 55` added. -/
def digs (f : Nat → Nat → Nat → Df) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | x :: L => ((digs f L).mul (2 ^ 112)).add (((f x.1 x.2.1 x.2.2).p.add (2 ^ 55)).sub (f x.1 x.2.1 x.2.2).m)

def forceL : List Nat → (List Nat → Bool) → Bool
  | [], k => k []
  | n :: L, k => fN n fun n => forceL L fun L => k (n :: L)

def forceLL : List (List Nat) → (List (List Nat) → Bool) → Bool
  | [], k => k []
  | n :: L, k => forceL n fun n => forceLL L fun L => k (n :: L)

/-- The packs for the five numbers. -/
def packs (A : List Af) (k : Packs → Bool) : Bool :=
  forceL (A.map fun u => digs u.at grid) fun l => forceLL (A.map fun u => A.map fun v => digs (u.mul v) grid) fun q => k ⟨l, q⟩

/-- An integer as a difference. -/
def Df.ofInt (n : Int) : Df := ⟨n.toNat, (-n).toNat⟩

def Af.of (u : Cube.L4) : Af := ⟨.ofInt u.p, .ofInt u.q, .ofInt u.r, .ofInt u.s⟩

/-- The test of a part of the 32 orthants for a cube. `H` are the outlines, `s` is the first orthant. -/
def cubeOK (M : Cube.Mem) (H : List (List KHold)) (s : Nat) (L : List KTree) : Bool :=
  packs [.of M.a, .of M.b, .of M.c, .of M.d, .of M.h] fun T => orthants T H L s

end NearSept.Kernel
