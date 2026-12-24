module

/-!
# A checker for the region where symmetric Noperts can be

A solid with the faces and the symmetry of the Septopert has three parameters `x, z, m`: The apex is `0`, its neighbors are `(-m, 1, 1)`,
`(1, -m, 1)`, `(1, 1, -m)`, and the other vertices are `z p k + x (p i + p j)`.  All polynomials in question have integer coefficients in these
parameters.  A `Tree` cuts the box `1/2 ≤ x ≤ 1`, `0 ≤ z ≤ 1/2`, `1/2 ≤ m ≤ 2` into smaller boxes.  For every one of these, one inequality shows
that the solids in it are locally Rupert, or the solids are similar to members of the Septopert's family in given cubes.

A polynomial is positive on a box if its Bernstein coefficients are.  They are computed in integers.  The unit of `x, z, m` is `2⁻¹⁶`.
The kernel is much faster with natural numbers than with integers. So a polynomial is given as the difference of two polynomials whose coefficients
are natural numbers.

This file has only definitions and imports nothing.  `FamilyDomainSound.lean` has the proof that the test is correct.
-/

@[expose] public section

namespace NearSept.Domain

/-! ## Evaluation in the kernel

`fN n k` and `fI n k` are equal to `k n`. But the kernel computes the number `n` first, and not again at every place where `k` uses it. -/

def fN (n : Nat) (k : Nat → Bool) : Bool :=
  match n with
  | 0 => k 0
  | .succ n => k (.succ n)

@[inherit_doc fN] def fI (n : Int) (k : Int → Bool) : Bool :=
  match n with
  | .ofNat n => fN n fun n => k (.ofNat n)
  | .negSucc n => fN n fun n => k (.negSucc n)

/-! ## Polynomials -/

structure T3 (α : Type) where
  (a b c : α)

/-- A polynomial of degree 4 in `m`, or five numbers. -/
structure V5 where
  (a b c d e : Nat)

/-- The coefficients of a polynomial of degree 2 in `x`, 2 in `z` and 4 in `m`. The term `x ^ i z ^ j m ^ k` has the position `i`, `j`, `k`. -/
abbrev Poly := T3 (T3 V5)

def V5.force (u : V5) (k : V5 → Bool) : Bool :=
  fN u.a fun a => fN u.b fun b => fN u.c fun c => fN u.d fun d => fN u.e fun e => k ⟨a, b, c, d, e⟩

def T3.force (P : T3 V5) (k : T3 V5 → Bool) : Bool := P.a.force fun a => P.b.force fun b => P.c.force fun c => k ⟨a, b, c⟩

def Poly.force (P : Poly) (k : Poly → Bool) : Bool := P.a.force fun a => P.b.force fun b => P.c.force fun c => k ⟨a, b, c⟩

/-- `p u + q v + r w`. (The kernel recognizes `Nat.add` faster than `+`.) -/
def V5.lin (p : Nat) (u : V5) (q : Nat) (v : V5) (r : Nat) (w : V5) : V5 :=
  ⟨((p.mul u.a).add (q.mul v.a)).add (r.mul w.a),
    ((p.mul u.b).add (q.mul v.b)).add (r.mul w.b),
    ((p.mul u.c).add (q.mul v.c)).add (r.mul w.c),
    ((p.mul u.d).add (q.mul v.d)).add (r.mul w.d),
    ((p.mul u.e).add (q.mul v.e)).add (r.mul w.e)⟩

def V5.dot (u v : V5) : Nat :=
  ((((u.a.mul v.a).add (u.b.mul v.b)).add (u.c.mul v.c)).add (u.d.mul v.d)).add (u.e.mul v.e)

/-- `p P + q Q + r R`. -/
def T3.lin (p : Nat) (P : T3 V5) (q : Nat) (Q : T3 V5) (r : Nat) (R : T3 V5) : T3 V5 :=
  ⟨V5.lin p P.a q Q.a r R.a, V5.lin p P.b q Q.b r R.b, V5.lin p P.c q Q.c r R.c⟩

/-- `p P + q Q + r R`. -/
def Poly.lin (p : Nat) (P : Poly) (q : Nat) (Q : Poly) (r : Nat) (R : Poly) : Poly :=
  ⟨T3.lin p P.a q Q.a r R.a, T3.lin p P.b q Q.b r R.b, T3.lin p P.c q Q.c r R.c⟩

/-- `n < p`, or `n ≤ p`. -/
def lt (strict : Bool) (n p : Nat) : Bool := match strict with
  | true => n.blt p
  | false => n.ble p

/-- The factors of `c₀`, .., `c₄` in the Bernstein coefficients of `c₀ + c₁ m + ..`, times `12 (2¹⁶)⁴`. -/
structure WM where
  (a b c d e : V5)

/-- The factors for the interval from `l` to `h`. -/
def wM (l h : Nat) (k : WM → Bool) : Bool :=
  let f (e₁ e₂ e₃ e₄ : Nat) : V5 := ⟨221360928884514619392, 844424930131968 * e₁, 8589934592 * e₂, 196608 * e₃, 12 * e₄⟩
  (f (4 * l) (6 * l ^ 2) (4 * l ^ 3) (l ^ 4)).force fun a =>
  (f (3 * l + h) (3 * l ^ 2 + 3 * l * h) (l ^ 3 + 3 * l ^ 2 * h) (l ^ 3 * h)).force fun b =>
  (f (2 * l + 2 * h) (l ^ 2 + 4 * l * h + h ^ 2) (2 * l ^ 2 * h + 2 * l * h ^ 2) (l ^ 2 * h ^ 2)).force fun c =>
  (f (l + 3 * h) (3 * l * h + 3 * h ^ 2) (3 * l * h ^ 2 + h ^ 3) (l * h ^ 3)).force fun d =>
  (f (4 * h) (6 * h ^ 2) (4 * h ^ 3) (h ^ 4)).force fun e => k ⟨a, b, c, d, e⟩

/-- The factors of `c₁` and `c₂` in the three Bernstein coefficients of `c₀ + c₁ x + c₂ x²`, times `2 (2¹⁶)²`. The factor of `c₀` is
`2 (2¹⁶)² = 8589934592`. -/
structure WQ where
  (a₁ a₂ b₁ b₂ c₁ c₂ : Nat)

/-- The factors for the interval from `l` to `h`. -/
def wQ (l h : Nat) (k : WQ → Bool) : Bool :=
  fN (65536 * (2 * l)) fun a₁ => fN (2 * l ^ 2) fun a₂ => fN (65536 * (l + h)) fun b₁ => fN (2 * l * h) fun b₂ =>
  fN (65536 * (2 * h)) fun c₁ => fN (2 * h ^ 2) fun c₂ => k ⟨a₁, a₂, b₁, b₂, c₁, c₂⟩

/-- The Bernstein coefficients of `P - N` in `m` have the sign. -/
def okM (st : Bool) (w : WM) (P N : V5) : Bool :=
  P.force fun P => N.force fun N => lt st (N.dot w.a) (P.dot w.a) && lt st (N.dot w.b) (P.dot w.b) && lt st (N.dot w.c) (P.dot w.c) &&
    lt st (N.dot w.d) (P.dot w.d) && lt st (N.dot w.e) (P.dot w.e)

/-- The Bernstein coefficients of `P - N` in `z` and `m` have the sign. -/
def okZ (st : Bool) (v : WQ) (w : WM) (P N : T3 V5) : Bool :=
  P.force fun P => N.force fun N =>
    okM st w (V5.lin 8589934592 P.a v.a₁ P.b v.a₂ P.c) (V5.lin 8589934592 N.a v.a₁ N.b v.a₂ N.c) &&
    okM st w (V5.lin 8589934592 P.a v.b₁ P.b v.b₂ P.c) (V5.lin 8589934592 N.a v.b₁ N.b v.b₂ N.c) &&
    okM st w (V5.lin 8589934592 P.a v.c₁ P.b v.c₂ P.c) (V5.lin 8589934592 N.a v.c₁ N.b v.c₂ N.c)

/-- A box, in units of `2⁻¹⁶`. -/
structure Bx where
  (x₀ x₁ z₀ z₁ m₀ m₁ : Nat)

/-- The Bernstein coefficients of `P - N` on the box have the sign. -/
def Poly.ok (P N : Poly) (st : Bool) (B : Bx) : Bool :=
  P.force fun P => N.force fun N => wQ B.x₀ B.x₁ fun u => wQ B.z₀ B.z₁ fun v => wM B.m₀ B.m₁ fun w =>
    okZ st v w (T3.lin 8589934592 P.a u.a₁ P.b u.a₂ P.c) (T3.lin 8589934592 N.a u.a₁ N.b u.a₂ N.c) &&
    okZ st v w (T3.lin 8589934592 P.a u.b₁ P.b u.b₂ P.c) (T3.lin 8589934592 N.a u.b₁ N.b u.b₂ N.c) &&
    okZ st v w (T3.lin 8589934592 P.a u.c₁ P.b u.c₂ P.c) (T3.lin 8589934592 N.a u.c₁ N.b u.c₂ N.c)

/-! ## The conditions -/

/-- `(m² + 2)` times the polynomial of the edge view, which is positive only if the solid is locally Rupert, is `polyEP - polyEN`. -/
def polyEP : Poly :=
  ⟨⟨⟨1, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 6, 0, 0, 0⟩, ⟨6, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨5, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyEP] def polyEN : Poly :=
  ⟨⟨⟨0, 2, 0, 0, 0⟩, ⟨3, 0, 1, 0, 0⟩, ⟨0, 2, 0, 0, 0⟩⟩,
    ⟨⟨5, 0, 1, 0, 0⟩, ⟨0, 4, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 6, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2) faceK` is `polyKP - polyKN`. -/
def polyKN : Poly :=
  ⟨⟨⟨3, 0, 1, 0, 0⟩, ⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 6, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyKN] def polyKP : Poly :=
  ⟨⟨⟨0, 2, 0, 0, 0⟩, ⟨3, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨5, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2)² faceA` is `polyAP - polyAN`. -/
def polyAP : Poly :=
  ⟨⟨⟨5, 0, 8, 0, 1⟩, ⟨0, 16, 0, 10, 0⟩, ⟨6, 0, 5, 0, 1⟩⟩,
    ⟨⟨0, 20, 0, 4, 0⟩, ⟨20, 0, 14, 0, 2⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨18, 0, 20, 0, 2⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyAP] def polyAN : Poly :=
  ⟨⟨⟨0, 4, 0, 0, 0⟩, ⟨9, 0, 1, 0, 0⟩, ⟨0, 4, 0, 2, 0⟩⟩,
    ⟨⟨19, 0, 26, 0, 3⟩, ⟨0, 24, 0, 12, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 24, 0, 8, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2)² faceB` is `polyBP - polyBN`. -/
def polyBP : Poly :=
  ⟨⟨⟨2, 0, 4, 0, 0⟩, ⟨0, 28, 0, 0, 0⟩, ⟨6, 0, 10, 0, 0⟩⟩,
    ⟨⟨0, 76, 0, 12, 3⟩, ⟨20, 0, 52, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨14, 0, 52, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyBP] def polyBN : Poly :=
  ⟨⟨⟨0, 24, 0, 8, 2⟩, ⟨11, 0, 32, 0, 1⟩, ⟨0, 16, 0, 4, 0⟩⟩,
    ⟨⟨13, 0, 46, 0, 0⟩, ⟨0, 64, 0, 8, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 72, 0, 8, 2⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2)² faceC` is `polyCP - polyCN`. -/
def polyCP : Poly :=
  ⟨⟨⟨5, 0, 8, 0, 1⟩, ⟨0, 12, 0, 6, 0⟩, ⟨6, 0, 5, 0, 1⟩⟩,
    ⟨⟨0, 24, 0, 8, 0⟩, ⟨20, 0, 14, 0, 2⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨18, 0, 20, 0, 2⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyCP] def polyCN : Poly :=
  ⟨⟨⟨0, 4, 0, 0, 0⟩, ⟨10, 0, 7, 0, 1⟩, ⟨0, 4, 0, 2, 0⟩⟩,
    ⟨⟨18, 0, 20, 0, 2⟩, ⟨0, 24, 0, 12, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 24, 0, 8, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2) faceα` is `polyαP - polyαN`. -/
def polyαP : Poly :=
  ⟨⟨⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩⟩,
    ⟨⟨4, 0, 1, 0, 0⟩, ⟨2, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyαP] def polyαN : Poly :=
  ⟨⟨⟨1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0⟩⟩,
    ⟨⟨0, 4, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨3, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-- `(m² + 2) faceβ` is `polyβP - polyβN`. -/
def polyβP : Poly :=
  ⟨⟨⟨3, 0, 1, 0, 0⟩, ⟨0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 10, 0, 0, 0⟩, ⟨4, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨8, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩
@[inherit_doc polyβP] def polyβN : Poly :=
  ⟨⟨⟨0, 2, 0, 0, 0⟩, ⟨3, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨9, 0, 2, 0, 0⟩, ⟨0, 4, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩,
    ⟨⟨0, 8, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩⟩

/-! ## The parameters of the family

The solid is a member of the family, scaled and translated. The scale times `den = 2050254183777578450200` and the scale times the three parameters
are linear combinations of `-m`, `1`, `2 x - z m`, `z + x (1 - m)`, the coordinates of the vertices. -/

structure V4 where
  (a b c d : Int)

/-- `den` times the scale of the member of the family. -/
def rowS : V4 := ⟨-10345916856064, 7207482624951, 7742929563034, 1051258532198⟩

/-- `den` times the scale times the first parameter. -/
def rowP : V4 := ⟨44779461515416100, 5262925296771200, 24865107788255300, -27803339693354400⟩

/-- `den` times the scale times the second parameter. -/
def rowQ : V4 := ⟨448472293900, 79084646469159300, -37002888675112900, -38259872690929800⟩

/-- `den` times the scale times the third parameter. -/
def rowR : V4 := ⟨-732474933000, -338881403500, 33353649372072800, -72297100301288000⟩

/-- `p u + q v`. -/
def V4.lin (p : Int) (u : V4) (q : Int) (v : V4) : V4 := ⟨p * u.a + q * v.a, p * u.b + q * v.b, p * u.c + q * v.c, p * u.d + q * v.d⟩

/-- `0 < n`, or `0 ≤ n`. -/
def sg (strict : Bool) (n : Int) : Bool := if strict then decide (0 < n) else decide (0 ≤ n)

def V4.dot (u v : V4) : Int := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d

/-- `(2¹⁶)²` times `-m`, `1`, `2 x - z m`, `z + x (1 - m)`, for `x, z, m` in units of `2⁻¹⁶`. -/
def corner (x z m : Nat) (k : V4 → Bool) : Bool :=
  fI (-(65536 * m)) fun a => fI (131072 * x - z * m) fun c => fI (65536 * (z + x) - x * m) fun d => k ⟨a, 4294967296, c, d⟩

/-- These numbers at the corners of a box. -/
def corners (B : Bx) (k : List V4 → Bool) : Bool :=
  corner B.x₀ B.z₀ B.m₀ fun a => corner B.x₀ B.z₀ B.m₁ fun b => corner B.x₀ B.z₁ B.m₀ fun c => corner B.x₀ B.z₁ B.m₁ fun d =>
  corner B.x₁ B.z₀ B.m₀ fun e => corner B.x₁ B.z₀ B.m₁ fun f => corner B.x₁ B.z₁ B.m₀ fun g => corner B.x₁ B.z₁ B.m₁ fun h =>
    k [a, b, c, d, e, f, g, h]

/-- The combination has the sign at the corners of a box. -/
def V4.ok (u : V4) (st : Bool) (C : List V4) : Bool :=
  fI u.a fun a => fI u.b fun b => fI u.c fun c => fI u.d fun d => C.all fun v => sg st (V4.dot ⟨a, b, c, d⟩ v)

/-- A cube in the space of the parameters: its center and half of its side. -/
structure Cb where
  (x y z h : Int)

/-- A box of parameters, in units of `1 / 256`. -/
structure Rg where
  (x₀ x₁ y₀ y₁ z₀ z₁ : Int)

/-- The smallest and the largest value of `256 u / rowS` at the corners, rounded down, and of `l` and `h`. -/
def bounds (u : V4) : List V4 → Int → Int → (Int → Int → Bool) → Bool
  | [], l, h, k => k l h
  | v :: C, l, h, k =>
    fI (256 * u.dot v / rowS.dot v) fun a => fI (if a < l then a else l) fun l => fI (if h < a then a else h) fun h => bounds u C l h k

/-- The range of the parameters on the box, if `k` accepts it. -/
def range (C : List V4) (k : Rg → Bool) : Bool :=
  bounds rowP C 1000000 (-1000000) fun x₀ x₁ => bounds rowQ C 1000000 (-1000000) fun y₀ y₁ =>
    bounds rowR C 1000000 (-1000000) fun z₀ z₁ => fI (x₁ + 1) fun x₁ => fI (y₁ + 1) fun y₁ => fI (z₁ + 1) fun z₁ =>
      k ⟨x₀, x₁, y₀, y₁, z₀, z₁⟩

/-- The parameters lie in the range. -/
def rangeOK (C : List V4) (R : Rg) : Bool :=
  rowS.ok true C && (V4.lin 256 rowP (-R.x₀) rowS).ok false C && (V4.lin (-256) rowP R.x₁ rowS).ok false C &&
  (V4.lin 256 rowQ (-R.y₀) rowS).ok false C && (V4.lin (-256) rowQ R.y₁ rowS).ok false C &&
  (V4.lin 256 rowR (-R.z₀) rowS).ok false C && (V4.lin (-256) rowR R.z₁ rowS).ok false C

/-- The cube contains the range. -/
def Cb.has (c : Cb) (R : Rg) : Bool :=
  decide (256 * (c.x - c.h) ≤ R.x₀) && decide (R.x₁ ≤ 256 * (c.x + c.h)) && decide (256 * (c.y - c.h) ≤ R.y₀) && decide (R.y₁ ≤ 256 * (c.y + c.h)) &&
  decide (256 * (c.z - c.h) ≤ R.z₀) && decide (R.z₁ ≤ 256 * (c.z + c.h))

/-- The inner parts of the cube and the range meet. -/
def Cb.meets (c : Cb) (R : Rg) : Bool :=
  decide (256 * (c.x - c.h) < R.x₁) && decide (R.x₀ < 256 * (c.x + c.h)) && decide (256 * (c.y - c.h) < R.y₁) && decide (R.y₀ < 256 * (c.y + c.h)) &&
  decide (256 * (c.z - c.h) < R.z₁) && decide (R.z₀ < 256 * (c.z + c.h))

/-- The two parts of a range, cut at a face of the cube. -/
def Cb.cut (c : Cb) (R : Rg) : Option (Rg × Rg) :=
  let t (v l h : Int) : Bool := decide (l < v) && decide (v < h)
  let x (v : Int) : Rg × Rg := (⟨R.x₀, v, R.y₀, R.y₁, R.z₀, R.z₁⟩, ⟨v, R.x₁, R.y₀, R.y₁, R.z₀, R.z₁⟩)
  let y (v : Int) : Rg × Rg := (⟨R.x₀, R.x₁, R.y₀, v, R.z₀, R.z₁⟩, ⟨R.x₀, R.x₁, v, R.y₁, R.z₀, R.z₁⟩)
  let z (v : Int) : Rg × Rg := (⟨R.x₀, R.x₁, R.y₀, R.y₁, R.z₀, v⟩, ⟨R.x₀, R.x₁, R.y₀, R.y₁, v, R.z₁⟩)
  if !c.meets R then none
  else if t (256 * (c.x - c.h)) R.x₀ R.x₁ then some (x (256 * (c.x - c.h)))
  else if t (256 * (c.x + c.h)) R.x₀ R.x₁ then some (x (256 * (c.x + c.h)))
  else if t (256 * (c.y - c.h)) R.y₀ R.y₁ then some (y (256 * (c.y - c.h)))
  else if t (256 * (c.y + c.h)) R.y₀ R.y₁ then some (y (256 * (c.y + c.h)))
  else if t (256 * (c.z - c.h)) R.z₀ R.z₁ then some (z (256 * (c.z - c.h)))
  else if t (256 * (c.z + c.h)) R.z₀ R.z₁ then some (z (256 * (c.z + c.h)))
  else none

/-- The cubes of the list that meet the range, and those of `S`. -/
def meeting (R : Rg) : List Cb → List Cb → (List Cb → Bool) → Bool
  | [], S, k => k S
  | c :: L, S, k => bif c.meets R then meeting R L (c :: S) k else meeting R L S k

/-- The cubes cover the range. The first argument bounds the number of cuts in a row. -/
def covers : Nat → List Cb → Rg → Bool
  | 0, _, _ => false
  | n + 1, L, R => meeting R L [] fun L => L.any (fun c => c.has R) || match L.findSome? fun c => c.cut R with
    | none => false
    | some q => covers n L q.1 && covers n L q.2

/-! ## The tree -/

/-- `x l h`, `z l h`, `m l h` cut the box in the middle; `l` is for the smaller values. The leaves give a reason:
* `gap`: `x - z < 1/2`.
* `edge`: The view next to an edge has one hill.
* `low`: The view in the plane of a face at the apex has one hill.
* `slide k`: In the view `p 0 + (k / 1024) p 1`, two sides of the shadow can slide along themselves.
* `cubes`: The solids are similar to members of the family in the cubes. -/
inductive Tree
  | x (l h : Tree)
  | z (l h : Tree)
  | m (l h : Tree)
  | gap
  | edge
  | low
  | slide (k : Nat)
  | cubes

/-- The test of a leaf on a box. -/
def leaf (L : List Cb) : Tree → Bx → Bool
  | .gap, B => decide (2 * B.x₁ < 2 * B.z₀ + 65536)
  | .edge, B => polyEP.ok polyEN true B
  | .low, B => polyKN.ok polyKP false B
  | .slide k, B =>
    (Poly.lin 1048576 polyAN (1024 * k) polyBN (k * k) polyCN).ok (Poly.lin 1048576 polyAP (1024 * k) polyBP (k * k) polyCP) true B &&
      (Poly.lin k polyβP 1024 polyαN 0 polyαN).ok (Poly.lin k polyβN 1024 polyαP 0 polyαP) true B
  | .cubes, B => corners B fun C => range C fun R => rangeOK C R && covers 30 L R
  | _, _ => false

def Tree.isCubes : Tree → Bool
  | .cubes => true
  | _ => false

/-- The test of a tree on a box: of the leaves `cubes` if `b` is true, and of the other leaves if `b` is false. (Two tests of the kernel need less
memory than one.) -/
def check (L : List Cb) (b : Bool) : Tree → Bx → Bool
  | .x l h, B => fN ((B.x₀ + B.x₁) / 2) fun v => check L b l ⟨B.x₀, v, B.z₀, B.z₁, B.m₀, B.m₁⟩ && check L b h ⟨v, B.x₁, B.z₀, B.z₁, B.m₀, B.m₁⟩
  | .z l h, B => fN ((B.z₀ + B.z₁) / 2) fun v => check L b l ⟨B.x₀, B.x₁, B.z₀, v, B.m₀, B.m₁⟩ && check L b h ⟨B.x₀, B.x₁, v, B.z₁, B.m₀, B.m₁⟩
  | .m l h, B => fN ((B.m₀ + B.m₁) / 2) fun v => check L b l ⟨B.x₀, B.x₁, B.z₀, B.z₁, B.m₀, v⟩ && check L b h ⟨B.x₀, B.x₁, B.z₀, B.z₁, v, B.m₁⟩
  | t, B => fN B.x₀ fun x₀ => fN B.x₁ fun x₁ => fN B.z₀ fun z₀ => fN B.z₁ fun z₁ => fN B.m₀ fun m₀ => fN B.m₁ fun m₁ =>
    decide (x₀ < x₁) && decide (z₀ < z₁) && decide (m₀ < m₁) && (bif t.isCubes == b then leaf L t ⟨x₀, x₁, z₀, z₁, m₀, m₁⟩ else true)

/-- The box `1/2 ≤ x ≤ 1`, `0 ≤ z ≤ 1/2`, `1/2 ≤ m ≤ 2`. -/
def root : Bx := ⟨32768, 65536, 0, 32768, 32768, 131072⟩

end NearSept.Domain
