module

public import SeptopertFamily.Basic

@[expose] public section

/-!
# The checker for the members of height below 7

This file has only definitions. `Sound.lean` proves that the check is correct, and `Rules.lean` has the data.

**Members.** The apex is moved to 0. The other parameters are `a - 12`, `b - 12`, `c - 12`, `d - 12` for natural numbers up to 24. It is enough to look at the members with
both triangles above the apex, the first one not above the second. The loops `allA` to `allD` run through all of them: each member has a code, and
at the end of a list the check tests that nothing is left.

**Codes.** A code is 1023 if one of the seven points lies in the hull of the others. Otherwise it is the number of a rule.

**Rules.** A rule is a Rupert passage for many members. The two rotations are the same for all of them, and the translation is linear in the parameters. The inner shadow must
lie strictly to the left of each edge of an outline of the outer shadow. For one edge and one inner vertex, that says that a quadratic form in the parameters is
positive.

**Kernel arithmetic.** The kernel multiplies large numbers quickly, but each step of a program costs some microseconds. So the coefficients of all these forms, at most
6 · 7 of them, are put into the lanes of one number: a digit for the base `2 ^ 128`. The kernel computes this for each rule only once. Then a member takes 14
multiplications and one test of the leading binary digits of all lanes. Negative numbers are represented modulo `2 ^ (128 * 42)`.
-/

namespace SeptopertFamily

/-- The number of binary digits of a lane. -/
def lane : ℕ := 128

/-- The numbers of this size have 42 lanes. -/
def size : ℕ := 2 ^ (lane * 42)

/-- `x` modulo `size`. -/
def residue (x : ℤ) : ℕ := (x % size).toNat

/-! ### Rules -/

/-- A quaternion with integer entries. -/
structure Quat where
  (w x y z : ℤ)

/-- The squared length. -/
def Quat.norm (q : Quat) : ℤ := q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z
/-- The first row of the rotation, times `q.norm`. -/
def Quat.row0 (q : Quat) : ℤ × ℤ × ℤ :=
  (q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z, 2 * (q.x * q.y - q.w * q.z), 2 * (q.x * q.z + q.w * q.y))
/-- The second row of the rotation, times `q.norm`. -/
def Quat.row1 (q : Quat) : ℤ × ℤ × ℤ :=
  (2 * (q.x * q.y + q.w * q.z), q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z, 2 * (q.y * q.z - q.w * q.x))

/-- A translation that is linear in the four parameters. -/
structure Shift where
  (a b c d : ℤ)

/-- A passage for many members: the outer and the inner rotation, the translation (in multiples of `1 / 2 ^ 20`, for each parameter), and the outline: some
vertices of the outer shadow, counterclockwise. -/
structure Rule where
  (outer inner : Quat)
  (tx ty : Shift)
  outline : List (Fin 7)

/-! ### Forms modulo `size` -/

/-- A linear form in four parameters. -/
structure Lin where
  (a b c d : ℕ)

/-- A quadratic form in four parameters. -/
structure Quad where
  (aa ab ac ad bb bc bd cc cd dd : ℕ)

namespace Lin

def add (u v : Lin) : Lin := ⟨Nat.add u.a v.a, Nat.add u.b v.b, Nat.add u.c v.c, Nat.add u.d v.d⟩
def smul (k : ℕ) (u : Lin) : Lin := ⟨Nat.mul k u.a, Nat.mul k u.b, Nat.mul k u.c, Nat.mul k u.d⟩
def sub (u v : Lin) : Lin := add u (smul (residue (-1)) v)
def mul (u v : Lin) : Quad :=
  ⟨Nat.mul u.a v.a, Nat.add (Nat.mul u.a v.b) (Nat.mul u.b v.a), Nat.add (Nat.mul u.a v.c) (Nat.mul u.c v.a), Nat.add (Nat.mul u.a v.d) (Nat.mul u.d v.a),
   Nat.mul u.b v.b, Nat.add (Nat.mul u.b v.c) (Nat.mul u.c v.b), Nat.add (Nat.mul u.b v.d) (Nat.mul u.d v.b),
   Nat.mul u.c v.c, Nat.add (Nat.mul u.c v.d) (Nat.mul u.d v.c), Nat.mul u.d v.d⟩

/-- The translation. -/
def ofShift (t : Shift) : Lin := ⟨residue t.a, residue t.b, residue t.c, residue t.d⟩

/-- The product of the row `m` with vertex `k` (`vtx`), if the apex is 0. -/
def vertex (m : ℤ × ℤ × ℤ) (k : Fin 7) : Lin :=
  match k with
  | 0 => ⟨residue m.1, residue (m.2.1 + m.2.2), 0, 0⟩
  | 1 => ⟨residue m.2.1, residue (m.1 + m.2.2), 0, 0⟩
  | 2 => ⟨residue m.2.2, residue (m.1 + m.2.1), 0, 0⟩
  | 3 => ⟨0, 0, residue m.1, residue (m.2.1 + m.2.2)⟩
  | 4 => ⟨0, 0, residue m.2.1, residue (m.1 + m.2.2)⟩
  | 5 => ⟨0, 0, residue m.2.2, residue (m.1 + m.2.1)⟩
  | 6 => ⟨0, 0, 0, 0⟩

/-- `f` for the seven vertices, one lane for each. -/
def pack7 (f : Fin 7 → Lin) : Lin :=
  let s := smul (2 ^ lane)
  add (f 0) (s (add (f 1) (s (add (f 2) (s (add (f 3) (s (add (f 4) (s (add (f 5) (s (f 6))))))))))))

end Lin

namespace Quad

def zero : Quad := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def add (u v : Quad) : Quad :=
  ⟨Nat.add u.aa v.aa, Nat.add u.ab v.ab, Nat.add u.ac v.ac, Nat.add u.ad v.ad, Nat.add u.bb v.bb, Nat.add u.bc v.bc, Nat.add u.bd v.bd, Nat.add u.cc v.cc,
   Nat.add u.cd v.cd, Nat.add u.dd v.dd⟩
def smul (k : ℕ) (u : Quad) : Quad :=
  ⟨Nat.mul k u.aa, Nat.mul k u.ab, Nat.mul k u.ac, Nat.mul k u.ad, Nat.mul k u.bb, Nat.mul k u.bc, Nat.mul k u.bd, Nat.mul k u.cc, Nat.mul k u.cd, Nat.mul k u.dd⟩
def sub (u v : Quad) : Quad := add u (smul (residue (-1)) v)

end Quad

/-- Each vertex of the outline with the next one; `f` comes after the last one. -/
def edges (f : Fin 7) : List (Fin 7) → List (Fin 7 × Fin 7)
  | [] => []
  | [i] => [(i, f)]
  | i :: j :: l => (i, j) :: edges f (j :: l)

namespace Rule

variable (r : Rule)

/-- The coordinates of the outer shadow of a vertex, times `r.outer.norm`. -/
def ox (k : Fin 7) : Lin := .vertex r.outer.row0 k
def oy (k : Fin 7) : Lin := .vertex r.outer.row1 k
/-- The coordinates of the moved inner shadow of a vertex, times `2 ^ 20 * r.outer.norm * r.inner.norm`. -/
def ix (k : Fin 7) : Lin :=
  .smul (residue r.outer.norm) (.add (.smul (2 ^ 20) (.vertex r.inner.row0 k)) (.smul (residue r.inner.norm) (.ofShift r.tx)))
def iy (k : Fin 7) : Lin :=
  .smul (residue r.outer.norm) (.add (.smul (2 ^ 20) (.vertex r.inner.row1 k)) (.smul (residue r.inner.norm) (.ofShift r.ty)))

/-- In lane `k`: how far the inner vertex `k` lies to the left of the way from the outer vertex `i` to `j`, times the denominators.
Here `X` and `Y` are the inner coordinates in seven lanes. -/
def edge (X Y : Lin) (i j : Fin 7) : Quad :=
  .add (.add (Lin.mul (.sub (r.oy i) (r.oy j)) X) (Lin.mul (.sub (r.ox j) (r.ox i)) Y))
    (.smul (2 ^ 20 * residue r.inner.norm * (1 + 2 ^ lane * (1 + 2 ^ lane * (1 + 2 ^ lane * (1 + 2 ^ lane * (1 + 2 ^ lane * (1 + 2 ^ lane)))))))
      (.sub (Lin.mul (r.ox i) (r.oy j)) (Lin.mul (r.ox j) (r.oy i))))

/-- Seven lanes for each edge in the list. -/
def form (X Y : Lin) : List (Fin 7 × Fin 7) → Quad
  | [] => .zero
  | (i, j) :: l => .add (r.edge X Y i j) (.smul (2 ^ (lane * 7)) (form X Y l))

/-- The edges of the outline. -/
def edges : List (Fin 7 × Fin 7) := SeptopertFamily.edges (r.outline.headD 0) r.outline

/-- The numbers fit into the lanes, and the rotations are rotations. -/
def ok : Bool :=
  !r.outline.isEmpty && Nat.ble r.edges.length 6 &&
  decide (0 < r.outer.norm) && decide (0 < r.inner.norm) && decide (r.outer.norm ≤ 2 ^ 24) && decide (r.inner.norm ≤ 2 ^ 24) &&
  [r.tx.a, r.tx.b, r.tx.c, r.tx.d, r.ty.a, r.ty.b, r.ty.c, r.ty.d].all fun t => decide (t.natAbs ≤ 2 ^ 30)

end Rule

/-! ### The test for one member -/

/-- A quadratic polynomial with coefficients modulo `size`. -/
structure Coeffs where
  (one a b c d aa ab ac ad bb bc bd cc cd dd : ℕ)

/-- `k x` modulo `size`. -/
def scaled (k : ℤ) (x : ℕ) : ℕ := Nat.mod (Nat.mul (residue k) x) size

/-- The form for the parameters `a - 12`, `b - 12`, `c - 12`, `d - 12`. -/
def Quad.coeffs (q : Quad) : Coeffs :=
  ⟨scaled 144 (q.aa + q.ab + q.ac + q.ad + q.bb + q.bc + q.bd + q.cc + q.cd + q.dd), scaled (-12) (2 * q.aa + q.ab + q.ac + q.ad), scaled (-12) (q.ab + 2 * q.bb + q.bc + q.bd),
   scaled (-12) (q.ac + q.bc + 2 * q.cc + q.cd), scaled (-12) (q.ad + q.bd + q.cd + 2 * q.dd),
   scaled 1 q.aa, scaled 1 q.ab, scaled 1 q.ac, scaled 1 q.ad, scaled 1 q.bb, scaled 1 q.bc, scaled 1 q.bd, scaled 1 q.cc, scaled 1 q.cd, scaled 1 q.dd⟩

/-- The value for the parameters `a - 12`, `b - 12`, `c - 12`, `d - 12`, modulo `size`. -/
def Coeffs.value (q : Coeffs) (a b c d : ℕ) : ℕ :=
  Nat.add (Nat.add q.one (Nat.mul a (Nat.add (Nat.add q.a (Nat.mul a q.aa)) (Nat.add (Nat.mul b q.ab) (Nat.add (Nat.mul c q.ac) (Nat.mul d q.ad))))))
  (Nat.add (Nat.mul b (Nat.add (Nat.add q.b (Nat.mul b q.bb)) (Nat.add (Nat.mul c q.bc) (Nat.mul d q.bd))))
  (Nat.add (Nat.mul c (Nat.add (Nat.add q.c (Nat.mul c q.cc)) (Nat.mul d q.cd))) (Nat.mul d (Nat.add q.d (Nat.mul d q.dd)))))

/-- `n` lanes with the number `x`. -/
def lanes (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => x + 2 ^ lane * lanes x n

/-- The leading digit of each of the first `n` lanes. -/
def tops (n : ℕ) : ℕ := lanes (2 ^ 127) n
/-- With this number added, the leading digit of a lane is 1 exactly if the number in the lane is positive. -/
def bias (n : ℕ) : ℕ := lanes (2 ^ 127 - 1) n

/-- All `n` lanes of the form are positive. -/
def Coeffs.pos (q : Coeffs) (n a b c d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.mod (Nat.add (q.value a b c d) (bias n)) size) (tops n)) (tops n)

/-- The rule gives a passage for the member `a - 12`, `b - 12`, `c - 12`, `d - 12`, 0. -/
def Rule.test (r : Rule) (a b c d : ℕ) : Bool :=
  r.ok && (r.form (.pack7 r.ix) (.pack7 r.iy) r.edges).coeffs.pos (7 * r.edges.length) a b c d

/-- Rule `i` of the list, for `i < 2 ^ k`. The digits of `i` say which halves of the list to skip. It doesn't depend on the member, so the kernel does this only once for
each rule. -/
def findRule : ℕ → ℕ → List Rule → Option Rule
  | 0, _, l => l.head?
  | k + 1, i, l =>
    match Nat.land i (Nat.pow 2 k) with
    | 0 => findRule k i l
    | _ + 1 => findRule k i (l.drop (Nat.pow 2 k))

/-- `(a, b, b)` is in the hull of the second triangle and the apex (`not_isNopert_of_vertex`), for `C ≤ D`. Here `C` and `D` are the heights of the two triangles over
the apex. The two cases are the signs of `c - d`. -/
def hull1 (C D a b c d : ℕ) : Bool :=
  (Nat.blt d c && Nat.ble (C * d + 2 * D * b) (C * c + 2 * D * a) && Nat.ble (C * d + D * a) (C * c + D * b)) ||
  (Nat.blt c d && Nat.ble (C * c + 2 * D * a) (C * d + 2 * D * b) && Nat.ble (C * c + D * b) (C * d + D * a))

/-- One of the points is in the hull of the others: a triangle is only a point, or one of the triangles is too small. -/
def hull (C D a b c d : ℕ) : Bool :=
  Nat.beq a b || Nat.beq c d || hull1 C D a b c d || (Nat.beq C D && hull1 D C c d a b)

/-- The test for one member. The code is the number of a rule, or 1023 if a point is in the hull of the others. -/
def member (rules : List Rule) (code a b c d : ℕ) : Bool :=
  match Nat.beq code 1023 with
  | true => hull (Nat.sub (a + 2 * b) 36) (Nat.sub (c + 2 * d) 36) a b c d
  | false =>
    match findRule 9 code rules with
    | none => false
    | some r => r.test a b c d

/-! ### All members -/

/-- The members with `d = d₀`, …, `d₀ + n - 1`; `w` has their codes, with ten binary digits each. -/
def allD (rules : List Rule) (a b c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, d, w => member rules (Nat.mod w 1024) a b c d && allD rules a b c n (Nat.succ d) (Nat.div w 1024)

/-- The members with these `a`, `b`, and `c = c₀`, … . -/
def allC (rules : List Rule) (a b : ℕ) : ℕ → List ℕ → Bool
  | c, [] => Nat.blt (min (min a b) 12 + 12) c
  | c, w :: l =>
    let d₀ := max (max (max a b) c - 12) ((a + 2 * b + (bif Nat.blt c a then 1 else 0) + 1 - c) / 2)
    allD rules a b c (min (min (min a b) c) 12 + 13 - d₀) d₀ w && allC rules a b (Nat.succ c) l

/-- The members with this `a`, and `b = b₀`, … . -/
def allB (rules : List Rule) (a : ℕ) : ℕ → List (List ℕ) → Bool
  | b, [] => Nat.blt (min a 12 + 12) b
  | b, l :: ls => allC rules a b (max a b - 12) l && allB rules a (Nat.succ b) ls

/-- The members with `a = a₀`, … . -/
def allA (rules : List Rule) : ℕ → List (List (List ℕ)) → Bool
  | a, [] => Nat.blt 24 a
  | a, l :: ls => allB rules a (max (a - 12) ((38 - a) / 2)) l && allA rules (Nat.succ a) ls

end SeptopertFamily

end
