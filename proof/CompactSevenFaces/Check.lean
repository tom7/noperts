module

public import Compact.LocalRep
public import Compact.LocalPack
public import MinimalityExtra.ThreefoldHexagon

@[expose] public section

/-!
# Solids with seven faces and a symmetry of order three: the checker

This file has only definitions. `Sound.lean` proves that the test is correct.

**What is proved.** Such a solid has four parameters in `[0, 1]`: the size and the position of the upper triangle or hexagon, the twist `s`, and `λ` for the height.
There are three charts, as in `ThreefoldBoxes.lean` and `ThreefoldHexagon.lean`. For all parameters there must be a view and a motion, nine numbers in all, with some
strict inequalities (`Free`): the view is on the right side of each face, and at the contour of the shadow all vertices move inward.

**Leaves.** The parameters are in a box, and the nine numbers are linear functions of the parameters. So each inequality says that a polynomial is
positive on the box. The polynomials are not written out: they come from the formulas in `ThreefoldBoxes.lean`, applied to expressions (`Expr`) in place of numbers.

**Kernel arithmetic.** As in `Compact/LocalCheck.lean`: the Bernstein coefficients of a polynomial on the box are the digits of one large integer. The expressions
and their degrees do not depend on the leaf, so the kernel works them out only once; only `Expr.ev` is computed for each leaf.
-/

namespace CompactSevenFaces

open Compact.Local MinimalityExtra.ThreefoldBoxes

/-! ## Arithmetic with fewer steps for the kernel -/

/-- `m - n` -/
noncomputable def natSub (m n : Nat) : Int := Nat.rec (Int.ofNat (Nat.sub m n)) (fun k _ => Int.negSucc k) (Nat.sub n m)

/-- `-m` -/
noncomputable def natNeg (m : Nat) : Int := Nat.rec (Int.ofNat 0) (fun k _ => Int.negSucc k) m

/-- `a + b` -/
noncomputable def add (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => natSub m (Nat.succ n)) b)
    (fun m => Int.rec (fun n => natSub n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

/-- `a - b` -/
noncomputable def sub (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => natSub m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => Int.negSucc (Nat.add m n)) (fun n => natSub n m) b) a

/-- `a b` -/
noncomputable def mul (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.mul m n)) (fun n => natNeg (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => natNeg (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

/-! ## Expressions -/

/-- An expression in the parameters `var i` and the nine numbers `wit j`. The two parts of a sum have the same degree. -/
inductive Expr where
  | num (n : Int)
  | var (i : Nat)
  | wit (j : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  /-- The same value; the degree is larger by `d`. -/
  | up (d : Deg) (a : Expr)

namespace Expr

/-- The degree of the `wit j`. -/
def one : Deg := ⟨1, 1, 1, 1, 0⟩

def deg : Expr → Deg
  | num _ => ⟨0, 0, 0, 0, 0⟩
  | var i => Deg.u i 1
  | wit _ => one
  | add a _ => a.deg
  | sub a _ => a.deg
  | mul a b => a.deg.add b.deg
  | up d a => d.add a.deg

/-- The degree in the numbers `wit j`. -/
def wdeg : Expr → Nat
  | num _ => 0
  | var _ => 0
  | wit _ => 1
  | add a b => Nat.max a.wdeg b.wdeg
  | sub a b => Nat.max a.wdeg b.wdeg
  | mul a b => Nat.add a.wdeg b.wdeg
  | up _ a => a.wdeg

/-- A bound for the sum of the absolute values of the coefficients. -/
def bound : Expr → Nat
  | num n => n.natAbs
  | var _ => 1
  | wit _ => 1
  | add a b => Nat.add a.bound b.bound
  | sub a b => Nat.add a.bound b.bound
  | mul a b => Nat.mul a.bound b.bound
  | up _ a => a.bound

def eqDeg (d e : Deg) : Bool := d.le e && e.le d

/-- The two parts of a sum have the same degree. -/
def ok : Expr → Bool
  | num _ => true
  | var i => Nat.blt i 4
  | wit _ => true
  | add a b => eqDeg a.deg b.deg && (a.ok && b.ok)
  | sub a b => eqDeg a.deg b.deg && (a.ok && b.ok)
  | mul a b => a.ok && b.ok
  | up d a => Nat.beq d.x4 0 && a.ok

/-- `K n`. The kernel computes `n` first, so it can see where the same numbers come again. -/
def withNat {α : Type} (n : Nat) (K : Nat → α) : α :=
  match n with
  | 0 => K 0
  | .succ m => K (.succ m)

/-- Raise the degrees to those of `d`, where they are smaller. -/
def lift (d : Deg) (a : Expr) : Expr :=
  match d.le a.deg with
  | true => a
  | false => withNat (Nat.sub d.x0 a.deg.x0) fun i => withNat (Nat.sub d.x1 a.deg.x1) fun j => withNat (Nat.sub d.x2 a.deg.x2) fun k =>
      withNat (Nat.sub d.x3 a.deg.x3) fun l => up ⟨i, j, k, l, 0⟩ a

instance : Add Expr := ⟨fun a b => add (lift b.deg a) (lift a.deg b)⟩
instance : Sub Expr := ⟨fun a b => sub (lift b.deg a) (lift a.deg b)⟩
instance : Mul Expr := ⟨mul⟩
instance : IntCast Expr := ⟨num⟩

/-- `∏ w_i ^ d_i` -/
def powers (w : V5 Int) (d : Deg) : Int := Int.mul (Int.mul (pw w.x0 d.x0) (pw w.x1 d.x1)) (Int.mul (pw w.x2 d.x2) (pw w.x3 d.x3))

/-- The value: parameter `i` is `x i / w i`, and all is multiplied by the power of `w` for the degree. -/
noncomputable def ev (x w : V5 Int) (u : Nat → Int) (e : Expr) : Int :=
  Expr.rec (fun n => n) (fun i => x.at i) (fun j => u j) (fun _ _ a b => CompactSevenFaces.add a b) (fun _ _ a b => CompactSevenFaces.sub a b)
    (fun _ _ a b => CompactSevenFaces.mul a b) (fun d _ a => CompactSevenFaces.mul (powers w d) a) e

end Expr

/-! ## The inequalities -/

/-- A family of solids: the formulas for the vertices, and the three faces at each vertex. -/
structure Family (R : Type) where
  par : Par R
  vert : Nat → R × R × R × R
  faces : Nat → Nat × Nat × Nat

/-- The view and the motion. -/
def W : Wit Expr := ⟨.wit 0, .wit 1, .wit 2, .wit 3, .wit 4, .wit 5, .wit 6, .wit 7, .wit 8⟩

/-- Positive if the vertex with the velocity `M` moves inward; `f` is a front face and `g` a back face. -/
def row (P : Par Expr) (M : Expr × Expr × Expr) (f g : Nat) : Expr := wall P W g * pair (cov P f) M - wall P W f * pair (cov P g) M

/-- The row for two faces, if one is a front face and the other one a back face. -/
def rowOf (P : Par Expr) (fr : Nat → Bool) (M : Expr × Expr × Expr) (f g : Nat) (l : List Expr) : List Expr :=
  match fr f, fr g with
  | true, false => row P M f g :: l
  | false, true => row P M g f :: l
  | _, _ => l

/-- The rows of the vertices less than `n`, and then the list `l`. -/
def rows (F : Family Expr) (fr : Nat → Bool) (l : List Expr) : Nat → List Expr
  | 0 => l
  | .succ v =>
    rowOf F.par fr (vel (.var 3) W (F.vert v)) (F.faces v).1 (F.faces v).2.1
      (rowOf F.par fr (vel (.var 3) W (F.vert v)) (F.faces v).2.1 (F.faces v).2.2
        (rowOf F.par fr (vel (.var 3) W (F.vert v)) (F.faces v).1 (F.faces v).2.2 (rows F fr l v)))

/-- The front faces `fr` are seen from the front, and the other faces less than `n` from behind. -/
def walls (P : Par Expr) (fr : Nat → Bool) : Nat → List Expr
  | 0 => []
  | .succ f => (match fr f with | true => wall P W f | false => ((0 : ℤ) : Expr) - wall P W f) :: walls P fr f

/-! ## Boxes and leaves -/

/-- A chart: the solids as expressions in the parameters, and the kinds of views, given by their front faces. -/
structure Chart where
  F : Family Expr
  front : Nat → Nat → Bool
  /-- At least the degree of each inequality. They are all used as polynomials of this degree: the Bernstein coefficients of the larger degree are closer to
  the values. -/
  d : Deg
  /-- The boxes with small solids are for another chart. -/
  small : V5 Nat → V5 Nat → Bool

/-- All the inequalities for the views of kind `t`. -/
def Chart.ineqs (C : Chart) (t : Nat) : List Expr := (rows C.F (C.front t) (walls C.F.par (C.front t) 7) 10).map (Expr.lift C.d)

/-- The bounds for the inequalities are less than `2 ^ c0`. -/
def c0 : Nat := 16

def allE (p : Expr → Bool) : List Expr → Bool
  | [] => true
  | e :: l => p e && allE p l

/-- The degrees and bounds are as they should be. -/
def Chart.good (C : Chart) (t : Nat) : Bool :=
  allE (fun e => (e.ok && Expr.eqDeg e.deg C.d) && (Nat.ble e.wdeg 2 && Nat.blt e.bound (Nat.pow 2 c0))) (C.ineqs t)

/-- The numbers of a leaf: `w` binary digits of `D` from the place `n` on, with sign. -/
def coef (w n D : Nat) : Int := num w (Nat.div D (Nat.pow 2 n))

/-- `a + ∑ b_i t_i`, where `t_i` goes from -1 to 1 in the box: nine numbers `a` of `m` digits, and then 36 numbers `b_i` of `n` digits. The `T_i` are the
products of `w_i (1 + y_i)`, or `w_i (y_i - 1)` for one of the `i`. -/
noncomputable def lin (m n D : Nat) (T T0 T1 T2 T3 : Int) (j : Nat) : Int :=
  let s := Nat.add (Nat.mul 9 m) (Nat.mul (Nat.mul 4 n) j)
  add (add (mul (coef m (Nat.mul m j) D) T) (mul (coef n s D) T0))
    (add (add (mul (coef n (Nat.add s n) D) T1) (mul (coef n (Nat.add s (Nat.mul 2 n)) D) T2)) (mul (coef n (Nat.add s (Nat.mul 3 n)) D) T3))

/-- `2 ^ k`, and so on. -/
def pows (k : V5 Nat) : V5 Nat := ⟨Nat.pow 2 k.x0, Nat.pow 2 k.x1, Nat.pow 2 k.x2, Nat.pow 2 k.x3, 1⟩

/-- `w (y - 1)` -/
def tnum (w : Nat) (y : Int) : Int := Int.mul (Int.ofNat w) (Int.sub y 1)

/-- `∏ (1 + y_i) ^ d_i` -/
def ones (y : V5 Int) (d : Deg) : Int := Expr.powers ⟨Int.add 1 y.x0, Int.add 1 y.x1, Int.add 1 y.x2, Int.add 1 y.x3, 1⟩ d

/-- All the inequalities are true, for `lin` with the values `x`, `w` of the parameters. The coefficients must be at least those of `ones`: so the inequality
is strict on the closed box. -/
noncomputable def ineqsOk (C : Chart) (t m n D b : Nat) (x w y : V5 Int) (den : V5 Nat) : Bool :=
  allE (fun e => pos (mask b C.d.size)
    (sub (e.ev x w (lin m n D (Int.mul (Int.mul w.x0 w.x1) (Int.mul w.x2 w.x3)) (Int.mul (Int.mul (tnum den.x0 y.x0) w.x1) (Int.mul w.x2 w.x3))
      (Int.mul (Int.mul w.x0 (tnum den.x1 y.x1)) (Int.mul w.x2 w.x3)) (Int.mul (Int.mul w.x0 w.x1) (Int.mul (tnum den.x2 y.x2) w.x3))
      (Int.mul (Int.mul w.x0 w.x1) (Int.mul w.x2 (tnum den.x3 y.x3))))) (ones y C.d))) (C.ineqs t)

/-- The number of binary digits for each digit of the large integer. -/
def bits (d : Deg) (m : Nat) (k : V5 Nat) : Nat :=
  Nat.add (Nat.add c0 (Nat.add (Nat.mul 2 m) 6)) (Nat.add (Nat.add (Nat.mul (Nat.succ k.x0) d.x0) (Nat.mul (Nat.succ k.x1) d.x1))
    (Nat.add (Nat.mul (Nat.succ k.x2) d.x2) (Nat.mul (Nat.succ k.x3) d.x3)))

/-- The box `[c, c + 1] / 2 ^ k`, as the ends for `Compact.Local.pts`. -/
def low (c : V5 Nat) : V5 Int := ⟨Int.ofNat c.x0, Int.ofNat c.x1, Int.ofNat c.x2, Int.ofNat c.x3, 0⟩
def high (c : V5 Nat) : V5 Int := ⟨Int.ofNat (Nat.succ c.x0), Int.ofNat (Nat.succ c.x1), Int.ofNat (Nat.succ c.x2), Int.ofNat (Nat.succ c.x3), 1⟩

/-- A leaf for the views of kind `t`, with the digits `D`. -/
noncomputable def leafOk (C : Chart) (t m n D : Nat) (k c : V5 Nat) : Bool :=
  (C.good t && Nat.ble (Nat.succ n) m) &&
    ineqsOk C t m n D (bits C.d m k) (pts (low c) (high c) (ys (bits C.d m k) C.d)) (wts (pows k) (ys (bits C.d m k) C.d)) (ys (bits C.d m k) C.d) (pows k)

/-! ## The tree -/

/-- The certificate for a box. -/
inductive Tree where
  /-- Split the box in the middle of variable `i`. -/
  | split (i : Nat) (l r : Tree)
  /-- The solids are small. -/
  | small
  /-- A leaf: the kind of the view, the sizes of the numbers, and their digits. -/
  | leaf (t m n D : Nat)

noncomputable def run (C : Chart) : Tree → V5 Nat → V5 Nat → Bool
  | .split i l r, k, c => Nat.blt i 4 && (run C l (k.put i (Nat.succ (k.at i))) (c.put i (Nat.mul 2 (c.at i))) &&
      run C r (k.put i (Nat.succ (k.at i))) (c.put i (Nat.succ (Nat.mul 2 (c.at i)))))
  | .small, k, c => C.small k c
  | .leaf t m n D, k, c => leafOk C t m n D k c

/-- `k` and `c` give a box in `[0, 1]`. -/
def isBox (k c : V5 Nat) : Bool :=
  Nat.blt c.x0 (Nat.pow 2 k.x0) && (Nat.blt c.x1 (Nat.pow 2 k.x1) && (Nat.blt c.x2 (Nat.pow 2 k.x2) && (Nat.blt c.x3 (Nat.pow 2 k.x3) &&
    (Nat.beq k.x4 0 && Nat.beq c.x4 0))))

/-- Some tree passes the test. -/
def Ok (C : Chart) (k c : V5 Nat) : Prop := ∃ T, isBox k c = true ∧ run C T k c = true

/-- Read a tree of depth less than `f` from the binary digits of `D`, the lowest first. -/
def readTree {α : Type} : Nat → Nat → (Tree → Nat → α) → α
  | 0, D, K => K .small D
  | .succ f, D, K =>
    match Nat.mod D 8 with
    | 4 => K .small (Nat.div D 8)
    | 5 =>
      let m := Nat.mod (Nat.div D 128) 32
      let n := Nat.mod (Nat.div D 4096) 32
      let s := Nat.pow 2 (Nat.add (Nat.mul 9 m) (Nat.mul 36 n))
      K (.leaf (Nat.mod (Nat.div D 8) 16) m n (Nat.mod (Nat.div D 131072) s)) (Nat.div D (Nat.mul 131072 s))
    | i => readTree f (Nat.div D 8) fun l D => readTree f D fun r D => K (.split i l r) D

/-- The test for the box `[c, c + 1] / 2 ^ k`, with the tree in the digits of `D`. -/
noncomputable def test (C : Chart) (k c : V5 Nat) (D : Nat) : Bool := readTree 64 D fun T _ => isBox k c && run C T k c

/-! ## The three charts -/

/-- The boxes where `x₀ + x₁ (1 + x₂) ≤ 3 / 8`. -/
def smallSum (k c : V5 Nat) : Bool :=
  let a := Nat.pow 2 k.x0; let b := Nat.pow 2 k.x1; let s := Nat.pow 2 k.x2
  Nat.ble (Nat.mul 8 (Nat.add (Nat.mul (Nat.succ c.x0) (Nat.mul b s)) (Nat.mul a (Nat.mul (Nat.succ c.x1) (Nat.add s (Nat.succ c.x2))))))
    (Nat.mul 3 (Nat.mul a (Nat.mul b s)))

/-- Solids with a triangle on the axis; the first chart, or the second one for small solids. -/
def triangle (first : Bool) : Chart where
  F := ⟨par first (.var 0) (.var 1) (.var 2), vert (par first (.var 0) (.var 1) (.var 2)), faces⟩
  front := front
  d := match first with | true => ⟨3, 5, 7, 3, 0⟩ | false => ⟨5, 5, 7, 3, 0⟩
  small k c := match first with | true => smallSum k c | false => false

/-- Solids with a hexagon on the axis. -/
def hexagon : Chart where
  F := ⟨MinimalityExtra.ThreefoldHexagon.par (.var 0) (.var 1) (.var 2),
    MinimalityExtra.ThreefoldHexagon.vert (MinimalityExtra.ThreefoldHexagon.par (.var 0) (.var 1) (.var 2)), MinimalityExtra.ThreefoldHexagon.faces⟩
  front := MinimalityExtra.ThreefoldHexagon.front
  d := ⟨3, 4, 5, 3, 0⟩
  small _ _ := false

end CompactSevenFaces

end
