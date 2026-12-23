module

public import Duopyramid.DuopyramidBox

/-! Enumeration of nonstationary supports. Each triple consists of
three sorted six-bit masks, packed high field first for lexicographic
comparison. This computation is independent of the tree generator. -/
@[expose] public section
namespace TriangularDuopyramid.Packed.Enum

def pop (m : ℕ) :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

def masks (n : ℕ) := (List.range 64).filter fun m => pop m == n+1

def pack (a b c : ℕ) := 4096*a + 64*b + c
def one (t : ℕ) := t >>> 12
def two (t : ℕ) := (t >>> 6) &&& 63
def three (t : ℕ) := t &&& 63

def triples (n : ℕ) : List ℕ :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n-i+1)).flatMap fun j =>
      (masks i).flatMap fun a =>
        (masks j).flatMap fun b =>
          if a ≤ b then
            ((masks (n-i-j)).filter fun c => b ≤ c).map (pack a b)
          else []

-- Each permutation gives the new bits for the three old bits.
def triangle : List (ℕ × ℕ × ℕ) :=
  [(1,2,4),(1,4,2),(2,1,4),(2,4,1),(4,1,2),(4,2,1)]

def perm (p : ℕ × ℕ × ℕ) (m : ℕ) :=
  p.1*(m &&& 1) + p.2.1*((m >>> 1) &&& 1) + p.2.2*((m >>> 2) &&& 1)

def table (p : ℕ × ℕ × ℕ) :=
  ((List.range 8).map fun m => perm p m <<< (3*m)).sum

def group := (triangle.map table).flatMap fun a => (triangle.map table).map fun b => (a,b)

def applyMask (g : ℕ × ℕ) (m : ℕ) :=
  ((g.1 >>> (3*(m &&& 7))) &&& 7) + 8*((g.2 >>> (3*(m >>> 3))) &&& 7)

def act (g : ℕ × ℕ) (t : ℕ) :=
  let a := applyMask g (one t)
  let b := applyMask g (two t)
  let c := applyMask g (three t)
  let lo := min a b
  let hi := max a b
  pack (min lo c) (max lo (min c hi)) (max hi c)

def least (t : ℕ) := group.foldl (fun acc g => min acc (act g t)) t
def stabilizer (t : ℕ) := group.filter fun g => act g t == t

def low (m : ℕ) :=
  if m &&& 1 != 0 then 0 else if m &&& 2 != 0 then 1 else
  if m &&& 4 != 0 then 2 else if m &&& 8 != 0 then 3 else
  if m &&& 16 != 0 then 4 else 5

def extras (i m : ℕ) : List (ℕ × ℕ) :=
  let a := m &&& (m-1)
  let b := a &&& (a-1)
  let c := b &&& (b-1)
  if a == 0 then [] else if b == 0 then [(i,low a)]
  else if c == 0 then [(i,low a),(i,low b)] else [(i,low a),(i,low b),(i,low c)]

def encode (t u : ℕ) :=
  let a := one t
  let b := two t
  let c := three t
  let d := one u
  let e := two u
  let f := three u
  let base := low a + 8*low b + 64*low c + 512*low d + 4096*low e + 32768*low f
  let rest := extras 0 a ++ extras 1 b ++ extras 2 c ++ extras 3 d ++ extras 4 e ++ extras 5 f
  match rest with
  | [i,j,k] => base + 262144*(i.1 + 8*j.1 + 64*k.1 + 512*(i.2 + 8*j.2 + 64*k.2))
  | _ => 0

def minor (a b : Linear) : Linear :=
  ⟨a.a*b.b-a.b*b.a,a.a*b.c-a.c*b.a,a.a*b.d-a.d*b.a,a.c*b.d-a.d*b.c⟩

/-- Determinant of the constant and the three linear columns of the
axis. Nonzero means full rank and the affine image misses zero. -/
def det (s : ℕ) :=
  let d := (box s).axis
  let x := minor d.a d.b
  let y := minor d.c d.d
  x.a*y.d + x.d*y.a + x.c*(d.c.b*d.d.c-d.c.c*d.d.b) +
    y.c*(d.a.b*d.b.c-d.a.c*d.b.b) - x.b*(d.c.b*d.d.d-d.c.d*d.d.b) -
    y.b*(d.a.b*d.b.d-d.a.d*d.b.b)

def heads (i : ℕ) := (triples i).filter fun t => least t == t

def suffixes (i t : ℕ) :=
  let g := stabilizer t
  (triples (3-i)).filterMap fun u =>
    if g.all (fun p => decide (u ≤ act p u)) then
      let s := encode t u
      if det s != 0 then some s else none
    else none

def codes := (List.range 2).flatMap fun i =>
  (heads i).flatMap fun t => suffixes i t

end TriangularDuopyramid.Packed.Enum
