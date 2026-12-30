module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certificates for boxes without solutions

A system of inequalities `0 ≤ f` between real numbers (the letters) has no solution in a box. The file contains a checker for certificates of this,
which the kernel evaluates in about 10 ms for a step with 50 gates, and the proof that the checker is right.

**The system** (`Sys`) is a list of gates. The registers `0, …, nv - 1` are the letters, and each gate computes one more register from earlier ones:
a constant, a sum, a difference, a product, a quotient, or a minimum. A row says that a register is not negative, perhaps only if another register
(the guard) is positive. A clause says that one of several lists of rows holds.

**The certificate** is a natural number, read from its low end in codes of 12 bits. The checker has a stack of boxes and looks at the one on top.
* `0 ≤ c < 64`: cut the box in the middle of letter `c`. The lower half is next.
* `64 ≤ c < 127`: one copy of the box for each alternative of clause `c - 64`.
* `c = 127`: the box is in a list of boxes that are treated in other theorems. So a long certificate can be split over several files.
* `128 ≤ c`: a *step* with the program `c - 128`. Then the weights of its rows follow, 12 bits each.

**A step** proves that a sum of rows, with weights that are not negative, is negative on the box. Then the box contains no solution. If the sum is
not negative everywhere, the points where it is not negative lie in a smaller box, which replaces the old one.

*Why a step is right.* First, the program computes an interval for every register (`Bnd`, `Enc`). A register of a row is not negative, so its
interval is cut at 0. Then it goes back from the last register to the letters. At each time it has a true inequality (`Claim`)

  `0 ≤ b + w₁ x₁ + ⋯ + wₙ xₙ`

for the registers so far. In the beginning, all `wᵢ` are 0. At a row with the weight `k`, the register `x ≥ 0` gets the coefficient `w + k`. A sum
`x + y` with the coefficient `w` is replaced by `w x + w y`. For a product, and `w > 0`, we use

  `2 x y ≤ (y₀ + y₁) x + (x₀ + x₁) y - (x₀ y₁ + x₁ y₀)`

on `[x₀, x₁] × [y₀, y₁]`, which is `(x - x₀) (y₁ - y) + (x₁ - x) (y - y₀) ≥ 0`, and a similar inequality for `w < 0` (`prod_le`, `le_prod`). For a
quotient `z = x / y`, the same inequalities for the product `y z = x` give a bound of `z` by `x` and `y`. The point is that a register that occurs in
several rows, or several times in a row, is replaced only once, with the sum of its coefficients. In the end only letters are left, and the
largest value on the box is easy to compute.

**Numbers.** Ends of intervals are integers, in units `2⁻²⁴`, of absolute value at most `2⁴⁸`. The interval `[a, b]` is the word
`(2⁵⁰ + b) + (2⁵⁰ - a) 2¹⁹²`; both halves are upper bounds, of `x` and of `-x`, so a difference of natural numbers that is cut at 0 does no harm. A
coefficient is a difference `p - q`, and its word is `p + q 2¹⁹²`. The words of all registers are the digits of one number, in base `2³⁸⁴`, the last
register first. Rounding errors are paid by a constant for each instruction. All ranges are checked: if a number is too large, or a divisor is
not positive, the step proves nothing and changes nothing.

The checker is written with recursors and with the functions on natural numbers that the kernel knows, since this is much faster.

**When to use it.** For a system that needs many boxes. A user gives the system as data, the programs (`Prog`; the kernel checks once that a
program belongs to the system), the certificate, and `decide +kernel`.

* `check_sound`: if the checker accepts, no box of the stack contains a solution. `Sys.closed` is the form for one box.
* `Sys.Closed.glue`: two halves of a box.
* `Sys.Closed.absurd`: the result for real numbers. A row is stated with ordinary formulas, since `S.value xs i` is the formula by definition.
-/

@[expose] public section

namespace MinimalityLibrary.EmptyBoxCertificate

/-! ### Constants -/

/-- 2^192: the two halves of a word -/
local notation "P192" => 6277101735386680763835789423207666416102355444464034512896
/-- 2^384: the words of a number -/
local notation "P384" => 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816
/-- 2^50: the offset of the ends -/
local notation "P50" => 1125899906842624
/-- 2^24: the unit -/
local notation "P24" => 16777216
/-- 2^48: the largest absolute value of an end -/
local notation "P48" => 281474976710656
/-- 2^50 + 2^48 -/
local notation "ENDMAX" => 1407374883553280
/-- 2^50 - 2^48 -/
local notation "ENDMIN" => 844424930131968
/-- (2^50 + 2^48 + 1) 2^192 - 1 -/
local notation "WORDMAX" => 8834235323891927925018222890395356414926842692044510892963475470497611775
/-- 2^50 + 2^242: the word of the number 0 -/
local notation "ONES" => 7067388259113537318333190002971674063309935587502475832487550705077321728
/-- 2^242 -/
local notation "P242" => 7067388259113537318333190002971674063309935587502475832486424805170479104
/-- 2^100 -/
local notation "P100" => 1267650600228229401496703205376
/-- 2^101 -/
local notation "P101" => 2535301200456458802993406410752
/-- 2^100 + 2^102 -/
local notation "P100_102" => 6338253001141147007483516026880
/-- 2^102 -/
local notation "P102" => 5070602400912917605986812821504
/-- 2^103 -/
local notation "P103" => 10141204801825835211973625643008
/-- 2^78 -/
local notation "P78" => 302231454903657293676544
/-- 2^51 -/
local notation "P51" => 2251799813685248
/-- 2^51 + 1 -/
local notation "P51_1" => 2251799813685249
/-- 2^24 - 1 -/
local notation "P24_1" => 16777215
/-- 2^125: the largest coefficient -/
local notation "P125" => 42535295865117307932921825928971026432
/-- 2^300: the offset of the constant -/
local notation "P300" => 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
/-- 2^301 -/
local notation "P301" => 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752
/-- 2^300 - 2^90: below this, the bound is negative -/
local notation "GOAL" => 2037035976334486086268445688409378161051468393665936250636140448116441260477956431284273152
/-- 2^96 -/
local notation "P96" => 79228162514264337593543950336
/-- 2^176 -/
local notation "P176" => 95780971304118053647396689196894323976171195136475136
/-- 2^177 -/
local notation "P177" => 191561942608236107294793378393788647952342390272950272
/-- 2^14: the longest program -/
local notation "P14" => 16384
/-- 2^76: the rounding error of an instruction -/
local notation "P76" => 75557863725914323419136

/-! ### The checker -/

set_option hygiene false in
local macro "bif!" c:term:max a:term:max b:term:max : term => `(Bool.rec (motive := fun _ => _) $b $a $c)
/-- An instruction makes a new register. `x`, `y`, `g` are places of earlier registers: `384` times the number of registers in between. `cst w` is a
constant with the word `w`; `row x` is a copy of `x`, which is not negative; `grow x g` is the same if `g` is positive. -/
inductive Op where
  | add (x y : Nat) | sub (x y : Nat) | mul (x y : Nat) | div (x y : Nat) | min (x y : Nat)
  | cst (w : Nat) | row (x : Nat) | grow (x g : Nat)
/-- The coefficients `W` and the constant `b` (with the offset `2³⁰⁰`) of an inequality. -/
structure St where (W b : Nat)

local macro "lo!" w:term:max : term => `(Nat.mod $w P192)
local macro "hi!" w:term:max : term => `(Nat.shiftRight $w 192)
local macro "fld!" Z:term:max x:term:max : term => `(Nat.mod (Nat.shiftRight $Z $x) P384)
local macro "pk!" v:term:max u:term:max : term => `(Nat.add $v (Nat.shiftLeft $u 192))
/-- The word of `-x`. -/
def swp (w : Nat) : Nat := pk! (hi! w) (lo! w)
noncomputable def mn (a b : Nat) : Nat := bif! (Nat.ble a b) a b
noncomputable def mx (a b : Nat) : Nat := bif! (Nat.ble a b) b a
/-- The product of two ends, with the offset `2¹⁰²`. -/
noncomputable def cr (a b : Nat) : Nat := Nat.sub (Nat.add (Nat.mul a b) P100_102) (Nat.mul P50 (Nat.add a b))
/-- Such a product in units `2⁻²⁴`, rounded up. -/
noncomputable def up (a : Nat) : Nat := Nat.sub (Nat.add (Nat.div (Nat.add a P24_1) P24) P50) P78
/-- The word of a product, from the four products of ends. -/
noncomputable def mulS (a b c d : Nat) : Nat :=
  pk! (up (mx (mx a b) (Nat.sub P103 (mn c d)))) (up (mx (mx c d) (Nat.sub P103 (mn a b))))
/-- The word of a product of numbers `≥ 0`: `T` is the product of the two words, `Q` their sum. -/
noncomputable def mulP (T Q : Nat) : Nat :=
  pk! (Nat.add (Nat.div (Nat.add (Nat.sub (Nat.add (lo! T) P100) (Nat.mul P50 (lo! Q))) P24_1) P24) P50)
    (Nat.sub P50 (Nat.div (Nat.sub (Nat.add (Nat.shiftRight T 384) P100) (Nat.mul P50 (hi! Q))) P24))
noncomputable def mulF (X Y : Nat) : Nat :=
  bif! (Nat.ble (hi! X) P50) (bif! (Nat.ble (hi! Y) P50) (mulP (Nat.mul X Y) (Nat.add X Y))
    (mulS (cr (lo! X) (lo! Y)) (cr (hi! X) (hi! Y)) (cr (hi! X) (lo! Y)) (cr (lo! X) (hi! Y))))
    (mulS (cr (lo! X) (lo! Y)) (cr (hi! X) (hi! Y)) (cr (hi! X) (lo! Y)) (cr (lo! X) (hi! Y)))
/-- An end of a quotient with the numerator `t`; the divisor lies in `[c, d]`. -/
noncomputable def dv (t c d : Nat) : Nat :=
  bif! (Nat.ble P50 t) (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub t P50) P24) (Nat.sub c 1)) c) P50)
    (Nat.sub P50 (Nat.div (Nat.mul (Nat.sub P50 t) P24) d))
/-- The word of a quotient; too large if the divisor is perhaps not positive. -/
noncomputable def divF (X Y : Nat) : Nat := bif! (Nat.ble P50 (hi! Y)) P384
  (pk! (dv (lo! X) (Nat.sub P50 (hi! Y)) (Nat.sub (lo! Y) P50)) (dv (hi! X) (Nat.sub P50 (hi! Y)) (Nat.sub (lo! Y) P50)))
/-- The word of a register that is not negative. -/
noncomputable def rowF (X : Nat) : Nat := bif! (Nat.ble (hi! X) P50) X (Nat.add (lo! X) P242)

/-- A true inequality that says nothing. -/
def fail : St := .mk 0 P301
local macro "at1!" W:term:max x:term:max P:term:max : term => `(Nat.add $W (Nat.shiftLeft $P $x))
/-- The new constant after a product with the coefficient `± m`. The digits of the product of the two words give `c`. -/
noncomputable def bd (b m c Q : Nat) : Nat := Nat.sub (Nat.add b (Nat.mul m (Nat.add c P101))) (Nat.mul m (Nat.mul P50 (Nat.add (lo! Q) (hi! Q))))
local macro "md!" T:term:max : term => `(lo! (hi! $T))
local macro "eo!" T:term:max : term => `(Nat.add (lo! $T) (Nat.shiftRight $T 384))
/-- Range check of the new word, then the rest of the program with it, then `k`. -/
noncomputable def go (z Z : Nat) (ih : Nat → St) (k : Nat → Nat → Nat → Nat → St) : St :=
  bif! (Nat.ble (lo! z) ENDMAX) (bif! (Nat.ble z WORDMAX)
    (St.rec (motive := fun _ => St) (fun W b => bif! (Nat.ble (lo! W) P125) (bif! (Nat.ble (lo! (hi! W)) P125) (k (Nat.shiftRight W 384) b (lo! W)
        (lo! (hi! W))) fail) fail) (ih (Nat.add z (Nat.shiftLeft Z 384)))) fail) fail
/-- The instructions, forward and then back. `Z` are the words of the registers so far, `L` the weights that are left, `ih` is the rest of the
program. In `rMul`, `U` and `V` are the cases of a coefficient `≥ 0` and `< 0`; the same for `rDiv`. -/
noncomputable def rAdd (x y : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St :=
  go (Nat.sub (Nat.add (fld! Z x) (fld! Z y)) ONES) Z (fun Z => ih Z L) (fun W b p q => .mk (at1! (at1! W x (pk! p q)) y (pk! p q)) b)
noncomputable def rSub (x y : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St :=
  go (Nat.sub (Nat.add (fld! Z x) (swp (fld! Z y))) ONES) Z (fun Z => ih Z L) (fun W b p q => .mk (at1! (at1! W x (pk! p q)) y (pk! q p)) b)
noncomputable def mulU (x y W b X Y m : Nat) : St := .mk (at1! (at1! W x (Nat.mul m Y)) y (Nat.mul m X)) (bd b m (md! (Nat.mul X Y)) (Nat.add X Y))
noncomputable def mulV (x y W b X Y m : Nat) : St := .mk (at1! (at1! W x (Nat.mul m (swp Y))) y (Nat.mul m (swp X))) (bd b m (eo! (Nat.mul X Y))
    (Nat.add X Y))
noncomputable def rMul' (x y : Nat) (ih : Nat → Nat → St) (Z L X Y : Nat) : St :=
  go (mulF X Y) Z (fun Z => ih Z L) (fun W b p q => bif! (Nat.ble q p)
    (mulU x y W b X Y (Nat.shiftRight (Nat.sub p q) 25)) (mulV x y W b X Y (Nat.shiftRight (Nat.sub q p) 25)))
noncomputable def rMul (x y : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St := rMul' x y ih Z L (fld! Z x) (fld! Z y)
noncomputable def divU (x y W b z Y s m : Nat) : St := .mk (at1! (at1! W x (Nat.shiftLeft m 25)) y (Nat.mul m (swp z)))
  (Nat.add (bd b m (eo! (Nat.mul Y z)) (Nat.add Y z)) (Nat.shiftLeft s 48))
noncomputable def divV (x y W b z Y s m : Nat) : St := .mk (at1! (at1! W x (Nat.shiftLeft m 217)) y (Nat.mul m z))
  (Nat.add (bd b m (md! (Nat.mul Y z)) (Nat.add Y z)) (Nat.shiftLeft s 48))
noncomputable def rDiv' (x y : Nat) (ih : Nat → Nat → St) (Z L z Y s : Nat) : St :=
  go z Z (fun Z => ih Z L) (fun W b p q => bif! (Nat.ble q p)
    (divU x y W b z Y s (Nat.div (Nat.sub p q) s)) (divV x y W b z Y s (Nat.div (Nat.sub q p) s)))
noncomputable def rDiv (x y : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St :=
  rDiv' x y ih Z L (divF (fld! Z x) (fld! Z y)) (fld! Z y) (Nat.sub (lo! (fld! Z y)) (hi! (fld! Z y)))
noncomputable def minU (x W b p q s : Nat) : St := .mk (at1! W x (pk! p q)) (Nat.add b (Nat.mul (Nat.sub q p) (Nat.sub s P51)))
noncomputable def rMin' (x y : Nat) (ih : Nat → Nat → St) (Z L X Y : Nat) : St :=
  go (pk! (mn (lo! X) (lo! Y)) (mx (hi! X) (hi! Y))) Z (fun Z => ih Z L) (fun W b p q =>
    bif! (Nat.ble (Nat.add (lo! X) (hi! Y)) (Nat.add (lo! Y) (hi! X))) (minU x W b p q (Nat.add (lo! X) (hi! Y))) (minU y W b p q (Nat.add (lo! Y)
        (hi! X))))
noncomputable def rMin (x y : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St := rMin' x y ih Z L (fld! Z x) (fld! Z y)
noncomputable def rCst (w : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St :=
  go w Z (fun Z => ih Z L) (fun W b p q => .mk W (Nat.sub (Nat.add b (Nat.add (Nat.mul p (lo! w)) (Nat.mul q (hi! w)))) (Nat.mul P50 (Nat.add p q))))
noncomputable def rRow' (x : Nat) (ih : Nat → Nat → St) (Z L X : Nat) : St :=
  bif! (Nat.ble P50 (lo! X))
    (go (rowF X) Z (fun Z => ih Z (Nat.shiftRight L 12)) (fun W b p q => .mk (at1! W x (pk! (Nat.add p (Nat.shiftLeft
        (Nat.mod L 4096) 80)) q)) b)) (.mk 0 0)
noncomputable def rRow (x : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St := rRow' x ih Z L (fld! Z x)
noncomputable def rGrow (x g : Nat) (ih : Nat → Nat → St) (Z L : Nat) : St := bif! (Nat.ble P50 (hi! (fld! Z g))) fail (rRow' x ih Z L (fld! Z x))

/-- The whole program. -/
noncomputable def run (l : List Op) : Nat → Nat → St :=
  List.rec (motive := fun _ => Nat → Nat → St) (fun _ _ => .mk 0 P300)
    (fun g _ => Op.rec (motive := fun _ => (Nat → Nat → St) → Nat → Nat → St) rAdd rSub rMul rDiv rMin rCst rRow rGrow g) l
/-- The bound at the letters: the maximum over the box. -/
noncomputable def top (d : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ b => b)
    (fun _ ih W X b => ih (Nat.shiftRight W 384) (Nat.shiftRight X 384) ((fun p q =>
      bif! (Nat.ble q p) (Nat.sub (Nat.add b (Nat.mul (Nat.sub p q) (lo! X))) (Nat.mul (Nat.sub p q) P50))
        (Nat.sub (Nat.add b (Nat.mul (Nat.sub q p) (lo! (hi! X)))) (Nat.mul (Nat.sub q p) P50))) (lo! W) (lo! (hi! W)))) d
/-- The new box: `V` is the excess of the bound. -/
noncomputable def cutBox (V d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih W X => Nat.add (Nat.shiftLeft (ih (Nat.shiftRight W 384) (Nat.shiftRight X 384)) 384) ((fun p q w =>
      bif! (Nat.ble p q) (bif! (Nat.ble q p) w (Nat.add (mn (lo! w) (Nat.sub (Nat.add (Nat.div V (Nat.sub q p)) P51_1) (hi! w))) (Nat.shiftLeft
          (hi! w) 192)))
        (Nat.add (lo! w) (Nat.shiftLeft (mn (hi! w) (Nat.sub (Nat.add (Nat.div V (Nat.sub p q)) P51_1) (lo! w))) 192)))
      (lo! W) (lo! (hi! W)) (Nat.mod X P384))) d
/-- The halves of a box: letter `j` below (`s = false`) or above (`s = true`) the middle. -/
noncomputable def half (s : Bool) (j : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun X => Nat.add (Nat.shiftLeft (Nat.shiftRight X 384) 384) ((fun w => (fun v =>
      bif! s (Nat.add (lo! w) (Nat.shiftLeft (Nat.sub P51 v) 192)) (Nat.add v (Nat.shiftLeft (hi! w) 192)))
      (Nat.div (Nat.sub (Nat.add (lo! w) P51) (hi! w)) 2)) (Nat.mod X P384)))
    (fun _ ih X => Nat.add (Nat.shiftLeft (ih (Nat.shiftRight X 384)) 384) (Nat.mod X P384)) j

/-! ### Systems and certificates -/

/-- A gate computes a register from earlier registers. -/
inductive Gate where
  | const (k : Int) | add (x y : Nat) | sub (x y : Nat) | mul (x y : Nat) | div (x y : Nat) | min (x y : Nat)
/-- The row `0 ≤ reg`, or `0 < guard → 0 ≤ reg`. -/
structure Row where
  (reg : Nat) (guard : Option Nat := none)
/-- The registers `0, …, nv - 1` are the letters; register `nv + i` is computed by gate `i`. All `rows` hold, and for every clause one of its
alternatives; `alts` lists the rows of every alternative. -/
structure Sys where
  (nv : Nat) (gates : List Gate) (rows : List Row) (alts : List (List Row) := []) (clauses : List (List Nat) := [])

/-- The row says that register `r` is not negative, with the guard `g`. -/
def Row.fits (w : Row) (r : Nat) (g : Option Nat) : Bool :=
  Nat.beq w.reg r && match w.guard, g with | none, none => true | some a, some b => Nat.beq a b | _, _ => false
/-- The rows that a program may use if it needs the alternatives with a bit in `need`. -/
def Sys.avail (S : Sys) (need : Nat) : List Row :=
  S.rows ++ (List.range S.alts.length).flatMap fun i => bif need.testBit i then S.alts.getD i [] else []
/-- The place `x` belongs to register `r` of the system. -/
def place (ms : List Nat) (x r : Nat) : Bool := Nat.beq (384 * (x / 384)) x && match ms[x / 384]? with | some a => Nat.beq a r | none => false
/-- The program computes registers of the system. `ms` are the numbers of the registers so far, the last one first; `gs` are the gates that are
left, and `i` is the number of the first of them; `ix` says how many gates are skipped before every new one. -/
def fits (av : List Row) : List Op → List Nat → List Nat → List Gate → Nat → Bool
  | [], _, _, _, _ => true
  | .row x :: l, ix, ms, gs, i => match ms[x / 384]? with
    | some r => place ms x r && av.any (·.fits r none) && fits av l ix (r :: ms) gs i | none => false
  | .grow x g :: l, ix, ms, gs, i => match ms[x / 384]?, ms[g / 384]? with
    | some r, some c => place ms x r && place ms g c && av.any (·.fits r (some c)) && fits av l ix (r :: ms) gs i | _, _ => false
  | o :: l, k :: ix, ms, gs, i => match gs.drop k with
    | g :: gs => fits av l ix ((i + k) :: ms) gs (i + k + 1) && match o, g with
      | .add x y, .add a b => place ms x a && place ms y b
      | .sub x y, .sub a b => place ms x a && place ms y b
      | .mul x y, .mul a b => place ms x a && place ms y b
      | .div x y, .div a b => place ms x a && place ms y b
      | .min x y, .min a b => place ms x a && place ms y b
      | .cst w, .const k => decide (((w % P192 : Nat) : Int) = P50 + k * P24 ∧
          ((w / P192 : Nat) : Int) = P50 - k * P24 ∧ k * P24 ≤ P48 ∧ -P48 ≤ k * P24)
      | _, _ => false
    | [] => false
  | _ :: _, [], _, _, _ => false

/-- A program for some rows of the system: `need` are the alternatives that it uses, `bits` is `12` times the number of its rows. -/
structure Prog (S : Sys) where
  (need bits : Nat) (ops : List Op) (ix : List Nat)
  (ok : (fits (S.avail need) ops ix (List.range S.nv) S.gates S.nv && Nat.ble ops.length 16384) = true)
/-- The programs of a certificate; the bits of the number, the lowest one first, are the way to the leaf. -/
inductive Tab (S : Sys) where
  | nil | leaf (p : Prog S) | node (l r : Tab S)
/-- `k` of the program with the number `c`; false if there is none. -/
noncomputable def Tab.find {S : Sys} (T : Tab S) : Nat → (Prog S → Bool) → Bool :=
  Tab.rec (motive := fun _ => Nat → (Prog S → Bool) → Bool) (fun _ _ => false) (fun p _ k => k p)
    (fun _ _ l r c k => bif! (Nat.beq (Nat.mod c 2) 0) (l (Nat.div c 2) k) (r (Nat.div c 2) k)) T
/-- A stack of boxes, each with the set of the alternatives chosen so far. -/
inductive Stk where
  | nil | cons (X s : Nat) (t : Stk)
/-- One copy of the box for each alternative in `l`. -/
noncomputable def push (X s : Nat) (l : List Nat) (t : Stk) : Stk :=
  List.rec (motive := fun _ => Stk) t (fun i _ r => .cons X (Nat.lor s (Nat.pow 2 i)) r) l
/-- `k` of the entry number `i`; false if there is none. -/
noncomputable def nth (k : List Nat → Bool) (l : List (List Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun c _ ih i => Nat.rec (motive := fun _ => Bool) (k c) (fun j _ => ih j) i) l
/-- The box is in the list. -/
noncomputable def known (X s : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun g _ r => bif! (Nat.beq X g.1) (bif! (Nat.beq s g.2) true r) r) l
/-- After a step: the box is closed, or replaced by the new one. -/
noncomputable def finish (nv X s D W b : Nat) (t : Stk) (ih : Nat → Stk → Bool) : Bool :=
  (fun e => bif! (Nat.ble GOAL e) (ih D (.cons (cutBox (Nat.sub e GOAL) nv W X) s t)) (ih D t)) (top nv W X b)
/-- A step, if the program uses only alternatives that are chosen. -/
noncomputable def step (nv X s D : Nat) (t : Stk) (ih : Nat → Stk → Bool) (need bits : Nat) (ops : List Op) : Bool :=
  bif! (Nat.beq (Nat.land s need) need)
    (St.rec (motive := fun _ => Bool) (fun W b => finish nv X s (Nat.shiftRight D bits) W b t ih) (run ops X D)) false
/-- What the code `c` does with the box on top of the stack. -/
noncomputable def act (S : Sys) (T : Tab S) (G : List (Nat × Nat)) (ih : Nat → Stk → Bool) (X s : Nat) (t : Stk) (D c : Nat) : Bool :=
  bif! (Nat.ble 128 c) (T.find (Nat.sub c 128) fun p => step S.nv X s D t ih p.need p.bits p.ops)
    (bif! (Nat.ble 64 c) (bif! (Nat.beq c 127) (bif! (known X s G) (ih D t) false) (nth (fun l => ih D (push X s l t)) S.clauses (Nat.sub c 64)))
      (ih D (.cons (half false c X) s (.cons (half true c X) s t))))
/-- The checker. `n` is at least the number of codes in `D`, plus one. `G` lists boxes that are treated elsewhere. -/
noncomputable def check (S : Sys) (T : Tab S) (G : List (Nat × Nat)) (n : Nat) : Nat → Stk → Bool :=
  Nat.rec (motive := fun _ => Nat → Stk → Bool) (fun _ _ => false)
    (fun _ ih D t => Stk.rec (motive := fun _ => Bool) true
      (fun X s t _ => act S T G ih X s t (Nat.shiftRight D 12) (Nat.mod D 4096)) t) n

/-! ### Soundness -/

theorem recBool {α : Type} (c : Bool) (a b : α) : (Bool.rec (motive := fun _ => α) b a c : α) = if c = true then a else b := by cases c <;> rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nshl (a k : ℕ) : Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k
theorem nshr (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
theorem p12 : 2 ^ 12 = 4096 := by norm_num
theorem p25 : 2 ^ 25 = 33554432 := by norm_num
theorem p48 : 2 ^ 48 = 281474976710656 := by norm_num
theorem p80 : 2 ^ 80 = 1208925819614629174706176 := by norm_num
theorem p192 : 2 ^ 192 = P192 := by norm_num
theorem p217 : 2 ^ 217 = 33554432 * P192 := by norm_num
theorem p384 : 2 ^ 384 = P384 := by rw [show 384 = 192 + 192 by norm_num, pow_add]; norm_num
theorem nble (a b : ℕ) : (Nat.ble a b = true) = (a ≤ b) := Nat.ble_eq
theorem nbeq (a b : ℕ) : (Nat.beq a b = true) = (a = b) := Nat.beq_eq
theorem sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith
theorem div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
theorem lt_div (a b : ℕ) (h : 0 < b) : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by
  have := Nat.lt_div_mul_add (a := a) h; exact_mod_cast this
theorem ceil_ge (a b : ℕ) (h : 0 < b) : (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * b := by
  have := Nat.lt_div_mul_add (a := a + (b - 1)) h
  have : a ≤ (a + (b - 1)) / b * b := by omega
  exact_mod_cast this

/-- The real number `x`, in units `2⁻²⁴`, lies in the interval of the word `w`. -/
def Enc (w : ℕ) (x : ℝ) : Prop :=
  w % P192 ≤ ENDMAX ∧ w / P192 ≤ ENDMAX ∧ x * P24 ≤ (w % P192 : ℕ) - P50 ∧ -(x * P24) ≤ (w / P192 : ℕ) - P50
def Bnd (w : ℕ) (x : ℝ) : Prop := x * P24 ≤ (w % P192 : ℕ) - P50 ∧ -(x * P24) ≤ (w / P192 : ℕ) - P50
theorem modM (v u : ℕ) (h : v < P192) : (v + u * P192) % P192 = v := by omega
theorem divM (v u : ℕ) (h : v < P192) : (v + u * P192) / P192 = u := by omega
/-- The two ends as numbers. -/
theorem Enc.ends {w : ℕ} {x : ℝ} (h : Enc w x) : ∃ v u : ℕ, w = v + u * P192 ∧ v ≤ ENDMAX ∧ u ≤ ENDMAX ∧ ENDMIN ≤ v ∧ ENDMIN ≤ u ∧
    x * P24 ≤ v - P50 ∧ -(x * P24) ≤ u - P50 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨w % P192, w / P192, by omega, h1, h2, ?_, ?_, h3, h4⟩
  · have : ((w / P192 : ℕ) : ℝ) ≤ ENDMAX := by exact_mod_cast h2
    have : (ENDMIN : ℝ) ≤ (w % P192 : ℕ) := by linarith
    exact_mod_cast this
  · have : ((w % P192 : ℕ) : ℝ) ≤ ENDMAX := by exact_mod_cast h1
    have : (ENDMIN : ℝ) ≤ (w / P192 : ℕ) := by linarith
    exact_mod_cast this
theorem Bnd.mk {v u : ℕ} {x : ℝ} (hv : v < P192) (h1 : x * P24 ≤ v - P50) (h2 : -(x * P24) ≤ u - P50) : Bnd (v + u * P192) x := by
  unfold Bnd; rw [modM v u hv, divM v u hv]; exact ⟨h1, h2⟩

/-! The forward step. -/

theorem fwd_add {X Y : ℕ} {x y : ℝ} (hx : Enc X x) (hy : Enc Y y) : Bnd (X + Y - ONES) (x + y) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hy.ends
  have e : v + u * P192 + (v' + u' * P192) - ONES = (v + v' - P50) + (u + u' - P50) * P192 := by omega
  rw [e]
  have a := sub_ge (v + v') P50
  have b := sub_ge (u + u') P50
  push_cast at a b
  exact Bnd.mk (by omega) (by linarith) (by linarith)
theorem enc_swap {X : ℕ} {x : ℝ} (hx : Enc X x) : Enc (X / P192 + X % P192 * P192) (-x) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  unfold Enc
  rw [modM v u (by omega), divM v u (by omega), modM u v (by omega), divM u v (by omega)]
  exact ⟨h2, h1, by linarith, by linarith⟩
theorem mul_corners {A B a b c d t : ℝ} (h1 : a ≤ A) (h2 : A ≤ b) (h3 : c ≤ B) (h4 : B ≤ d) (h5 : a * c ≤ t) (h6 : a * d ≤ t) (h7 : b * c ≤ t)
    (h8 : b * d ≤ t) : A * B ≤ t := by
  have key : ∀ e, a * e ≤ t → b * e ≤ t → A * e ≤ t := fun e he hf => by
    rcases le_total 0 e with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h2 h]
    · nlinarith [mul_le_mul_of_nonpos_right h1 h]
  have hc := key c h5 h7
  have hd := key d h6 h8
  rcases le_total 0 A with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h4 h]
  · nlinarith [mul_le_mul_of_nonpos_left h3 h]
theorem cr_eq {a b : ℕ} (ha : a ≤ ENDMAX) (hb : b ≤ ENDMAX) (ha' : ENDMIN ≤ a) (hb' : ENDMIN ≤ b) :
    ((cr a b : ℕ) : ℝ) = ((a : ℝ) - P50) * (b - P50) + P102 ∧ cr a b ≤ P103 := by
  have a1 : (a : ℝ) ≤ ENDMAX := by exact_mod_cast ha
  have b1 : (b : ℝ) ≤ ENDMAX := by exact_mod_cast hb
  have a2 : (ENDMIN : ℝ) ≤ a := by exact_mod_cast ha'
  have b2 : (ENDMIN : ℝ) ≤ b := by exact_mod_cast hb'
  have h1 : ((a : ℝ) - P50) * (b - P50) ≤ P96 := by
    refine mul_corners (a := -P48) (b := P48) (c := -P48) (d := P48) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have h2 : (-((a : ℝ) - P50)) * (b - P50) ≤ P96 := by
    refine mul_corners (a := -P48) (b := P48) (c := -P48) (d := P48) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have h : P50 * (a + b) ≤ a * b + P100_102 := by
    have : (P50 : ℝ) * (a + b) ≤ a * b + P100_102 := by nlinarith
    exact_mod_cast this
  have e : ((cr a b : ℕ) : ℝ) = ((a : ℝ) - P50) * (b - P50) + P102 := by
    unfold cr; simp only [nadd, nsub, nmul]; rw [Nat.cast_sub h]; push_cast; ring
  refine ⟨e, ?_⟩
  have : ((cr a b : ℕ) : ℝ) ≤ P103 := by rw [e]; linarith
  exact_mod_cast this
theorem up_ge (a : ℕ) : (a : ℝ) - P102 ≤ (((up a : ℕ) : ℝ) - P50) * P24 := by
  unfold up; simp only [nadd, nsub, ndiv]
  have h := ceil_ge a P24 (by norm_num)
  have k := sub_ge ((a + (P24 - 1)) / P24 + P50) P78
  push_cast at h k ⊢
  norm_num at h k ⊢
  linarith
theorem up_lt {a : ℕ} (h : a ≤ P103) : up a < P192 := by unfold up; simp only [nadd, nsub, ndiv]; omega
theorem le_mx (a b : ℕ) : a ≤ mx a b ∧ b ≤ mx a b := by
  unfold mx; simp only [recBool, nble]; split_ifs with h <;> omega
theorem mn_le (a b : ℕ) : mn a b ≤ a ∧ mn a b ≤ b := by
  unfold mn; simp only [recBool, nble]; split_ifs with h <;> omega
theorem mx_le {a b c : ℕ} (h : a ≤ c) (h' : b ≤ c) : mx a b ≤ c := by
  unfold mx; rw [recBool]; split_ifs <;> assumption
theorem corner_bound {a b c d : ℕ} {t : ℝ} (hc : c ≤ P103) (h : ∀ s : ℝ, (a : ℝ) - P102 ≤ s → (b : ℝ) - P102 ≤ s → P102 - (c : ℝ) ≤ s → P102 -
    (d : ℝ) ≤ s → t ≤ s) :
    t ≤ (((up (mx (mx a b) (P103 - mn c d)) : ℕ) : ℝ) - P50) * P24 := by
  have hm := le_mx (mx a b) (P103 - mn c d)
  have hab := le_mx a b
  have hcd := mn_le c d
  have h1 : a ≤ mx (mx a b) (P103 - mn c d) := by omega
  have h2 : b ≤ mx (mx a b) (P103 - mn c d) := by omega
  have h3 : P103 ≤ mx (mx a b) (P103 - mn c d) + c := by omega
  have h4 : P103 ≤ mx (mx a b) (P103 - mn c d) + d := by omega
  refine le_trans ?_ (up_ge _)
  generalize mx (mx a b) (P103 - mn c d) = m at *
  have h1' : (a : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ m := by exact_mod_cast h2
  have h3' : (P103 : ℝ) ≤ m + c := by exact_mod_cast h3
  have h4' : (P103 : ℝ) ≤ m + d := by exact_mod_cast h4
  exact h _ (by linarith) (by linarith) (by linarith) (by linarith)
theorem dig3 {A B : ℕ} (C : ℕ) (hA : A < P192) (hB : B < P192) :
    (A + B * P192 + C * P384) % P192 = A ∧ (A + B * P192 + C * P384) / P192 % P192 = B ∧ (A + B * P192 + C * P384) / P384 = C := by
  refine ⟨by omega, by omega, by omega⟩
/-- The digits of a product of two words. -/
theorem digits {v u v' u' : ℕ} (h1 : v ≤ ENDMAX) (h2 : u ≤ ENDMAX) (k1 : v' ≤ ENDMAX) (k2 : u' ≤ ENDMAX) :
    ((v + u * P192) * (v' + u' * P192)) % P192 = v * v' ∧ ((v + u * P192) * (v' + u' * P192)) / P192 % P192 = v * u' + u * v' ∧
      ((v + u * P192) * (v' + u' * P192)) / P384 = u * u' := by
  have e : (v + u * P192) * (v' + u' * P192) = v * v' + (v * u' + u * v') * P192 + (u * u') * P384 := by ring
  rw [e]
  have a := Nat.mul_le_mul h1 k1
  have b := Nat.mul_le_mul h1 k2
  have c := Nat.mul_le_mul h2 k1
  exact dig3 _ (by omega) (by omega)
theorem fwd_mulS {v u v' u' : ℕ} {A B C : ℝ} (hC : C * P24 * P24 = A * B) (h1 : v ≤ ENDMAX) (h2 : u ≤ ENDMAX) (h3 : ENDMIN ≤ v) (h4 : ENDMIN ≤ u)
    (h5 : A ≤ v - P50)
    (h6 : -A ≤ u - P50) (k1 : v' ≤ ENDMAX) (k2 : u' ≤ ENDMAX) (k3 : ENDMIN ≤ v') (k4 : ENDMIN ≤ u') (k5 : B ≤ v' - P50) (k6 : -B ≤ u' - P50) :
    Bnd (mulS (cr v v') (cr u u') (cr u v') (cr v u')) C := by
  obtain ⟨e1, f1⟩ := cr_eq h1 k1 h3 k3
  obtain ⟨e2, f2⟩ := cr_eq h2 k2 h4 k4
  obtain ⟨e3, f3⟩ := cr_eq h2 k1 h4 k3
  obtain ⟨e4, f4⟩ := cr_eq h1 k2 h3 k4
  have H1 := corner_bound (a := cr v v') (b := cr u u') (c := cr u v') (d := cr v u') (t := A * B) f3 fun s a b c d => by
    rw [e1] at a; rw [e2] at b; rw [e3] at c; rw [e4] at d
    refine mul_corners (a := -((u : ℝ) - P50)) (b := (v : ℝ) - P50) (c := -((u' : ℝ) - P50)) (d :=
        (v' : ℝ) - P50) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have H2 := corner_bound (a := cr u v') (b := cr v u') (c := cr v v') (d := cr u u') (t := (-A) * B) f1 fun s a b c d => by
    rw [e3] at a; rw [e4] at b; rw [e1] at c; rw [e2] at d
    refine mul_corners (a := -((v : ℝ) - P50)) (b := (u : ℝ) - P50) (c := -((u' : ℝ) - P50)) (d :=
        (v' : ℝ) - P50) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have L := up_lt (mx_le (mx_le f1 f2) (Nat.sub_le P103 (mn (cr u v') (cr v u'))))
  unfold mulS
  simp only [nadd, nsub, nshl, p192]
  generalize up (mx (mx (cr v v') (cr u u')) (P103 - mn (cr u v') (cr v u'))) = P at *
  generalize up (mx (mx (cr u v') (cr v u')) (P103 - mn (cr v v') (cr u u'))) = Q at *
  exact Bnd.mk L (by linarith) (by linarith)
theorem fwd_mulP {v u v' u' : ℕ} {A B C : ℝ} (hC : C * P24 * P24 = A * B) (h1 : v ≤ ENDMAX) (h2 : u ≤ ENDMAX) (h5 : A ≤ v - P50)
    (h6 : -A ≤ u - P50) (k1 : v' ≤ ENDMAX) (k2 : u' ≤ ENDMAX) (k5 : B ≤ v' - P50) (k6 : -B ≤ u' - P50) (g1 : u ≤ P50) (g2 : u' ≤ P50) :
    Bnd (mulP ((v + u * P192) * (v' + u' * P192)) (v + u * P192 + (v' + u' * P192))) C := by
  obtain ⟨d1, d2, d3⟩ := digits h1 h2 k1 k2
  have e : v + u * P192 + (v' + u' * P192) = (v + v') + (u + u') * P192 := by ring
  have q1 := Nat.mul_le_mul h1 k1
  have g1' : (u : ℝ) ≤ P50 := by exact_mod_cast g1
  have g2' : (u' : ℝ) ≤ P50 := by exact_mod_cast g2
  unfold mulP
  simp only [nadd, nsub, nmul, ndiv, nmod, nshl, nshr, p192, p384]
  rw [e, d1, d3, modM (v + v') (u + u') (by omega), divM (v + v') (u + u') (by omega)]
  have a := sub_ge (v * v' + P100) (P50 * (v + v'))
  have b := ceil_ge (v * v' + P100 - P50 * (v + v')) P24 (by norm_num)
  have c : (A) * (B) ≤ ((v : ℝ) - P50) * (v' - P50) := mul_le_mul h5 k5 (by linarith) (by linarith)
  have c' : P50 * (u + u') ≤ u * u' + P100 := by
    have : (P50 : ℝ) * (u + u') ≤ u * u' + P100 := by nlinarith [mul_nonneg (sub_nonneg.2 g1') (sub_nonneg.2 g2')]
    exact_mod_cast this
  have a' := div_le (u * u' + P100 - P50 * (u + u')) P24
  have b' := sub_ge P50 ((u * u' + P100 - P50 * (u + u')) / P24)
  rw [Nat.cast_sub c'] at a'
  have d : ((P50 : ℝ) - u) * (P50 - u') ≤ A * B := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have l : v * v' + P100 - P50 * (v + v') ≤ v * v' + P100 := Nat.sub_le _ _
  rw [show (P24 - 1 : ℕ) = P24_1 by norm_num] at b
  generalize (u * u' + P100 - P50 * (u + u')) / P24 = Q at *
  generalize v * v' + P100 - P50 * (v + v') = P at *
  refine Bnd.mk ?_ ?_ ?_
  · generalize v * v' = vv at *; omega
  · generalize (P + P24_1) / P24 = P' at *
    push_cast at a b ⊢; linarith
  · push_cast at a' b' ⊢; linarith
theorem mulF_eq (X Y : ℕ) : mulF X Y = if X / P192 ≤ P50 then if Y / P192 ≤ P50 then mulP (X * Y) (X + Y)
      else mulS (cr (X % P192) (Y % P192)) (cr (X / P192) (Y / P192)) (cr (X / P192) (Y % P192)) (cr (X % P192) (Y / P192))
    else mulS (cr (X % P192) (Y % P192)) (cr (X / P192) (Y / P192)) (cr (X / P192) (Y % P192)) (cr (X % P192) (Y / P192)) := by
  unfold mulF; simp only [recBool, nble, nmod, nshr, nmul, nadd, p192]
theorem divF_eq (X Y : ℕ) : divF X Y = if P50 ≤ Y / P192 then P384 else
    dv (X % P192) (P50 - Y / P192) (Y % P192 - P50) + dv (X / P192) (P50 - Y / P192) (Y % P192 - P50) * P192 := by
  unfold divF; simp only [recBool, nble, nmod, nshr, nshl, nadd, nsub, p192]
theorem rowF_eq (X : ℕ) : rowF X = if X / P192 ≤ P50 then X else X % P192 + P242 := by
  unfold rowF; simp only [recBool, nble, nmod, nshr, nadd, p192]
theorem fwd_mul {X Y : ℕ} {x y : ℝ} (hx : Enc X x) (hy : Enc Y y) : Bnd (mulF X Y) (x * y) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hy.ends
  have hC : (x * y) * P24 * P24 = (x * P24) * (y * P24) := by ring
  have s := fwd_mulS (C := x * y) hC h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6
  rw [mulF_eq, modM v u (by omega), divM v u (by omega), modM v' u' (by omega), divM v' u' (by omega)]
  split_ifs with g1 g2
  · exact fwd_mulP hC h1 h2 h5 h6 k1 k2 k5 k6 g1 g2
  · exact s
  · exact s
theorem dv_lt {t c d : ℕ} (ht : t ≤ ENDMAX) (hc : c ≤ P50) : dv t c d < P192 := by
  unfold dv; simp only [recBool, nble, nadd, nsub, nmul, ndiv]
  have j : (t - P50) * P24 ≤ ENDMAX * P24 := Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) ht)
  have k := Nat.div_le_self ((t - P50) * P24 + (c - 1)) c
  split_ifs
  · generalize ((t - P50) * P24 + (c - 1)) / c = q at *
    omega
  · exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
theorem dv_ge {t c d : ℕ} {A B : ℝ} (ht : A ≤ (t : ℝ) - P50) (h0 : 0 < c) (hc : (c : ℝ) ≤ B) (hd : B ≤ (d : ℝ)) :
    A / B * P24 ≤ (dv t c d : ℕ) - P50 := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast h0
  have B0 : 0 < B := by linarith
  have d0 : (0 : ℝ) < d := by linarith
  unfold dv; simp only [recBool, nble, nadd, nsub, nmul, ndiv]
  rw [div_mul_eq_mul_div, div_le_iff₀ B0]
  split_ifs with h
  · have a := ceil_ge ((t - P50) * P24) c h0
    rw [Nat.cast_mul, Nat.cast_sub h] at a
    have : (0 : ℝ) ≤ (((t - P50) * P24 + (c - 1)) / c : ℕ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    generalize ((((t - P50) * P24 + (c - 1)) / c : ℕ) : ℝ) = q at *
    push_cast at a ⊢
    nlinarith [mul_le_mul_of_nonneg_left hc this]
  · have h' : t ≤ P50 := by omega
    have a := div_le ((P50 - t) * P24) d
    have b := sub_ge P50 ((P50 - t) * P24 / d)
    rw [Nat.cast_mul ((P50 - t)), Nat.cast_sub h'] at a
    have : (0 : ℝ) ≤ ((P50 - t) * P24 / d : ℕ) := Nat.cast_nonneg _
    generalize (((P50 - t) * P24 / d : ℕ) : ℝ) = q at *
    push_cast at a b ⊢
    nlinarith [mul_le_mul_of_nonneg_left hd this]
theorem fwd_div {X Y : ℕ} {x y : ℝ} (hx : Enc X x) (hy : Enc Y y) (h : ¬ P50 ≤ Y / P192) : Bnd (divF X Y) (x / y) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hy.ends
  rw [divM v' u' (by omega)] at h
  have hu : (u' : ℝ) ≤ P50 := by exact_mod_cast (by omega : u' ≤ P50)
  have c1 : ((P50 - u' : ℕ) : ℝ) ≤ y * P24 := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have c0 : (0 : ℝ) < ((P50 - u' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P50 - u')
  have hv : P50 ≤ v' := by
    have : (P50 : ℝ) ≤ v' := by linarith
    exact_mod_cast this
  have c2 : y * P24 ≤ ((v' - P50 : ℕ) : ℝ) := by rw [Nat.cast_sub hv]; push_cast; linarith
  have e : x / y = (x * P24) / (y * P24) := by rw [mul_div_mul_right _ _ (by norm_num)]
  have a1 := dv_ge h5 (by omega) c1 c2
  have b1 := dv_ge h6 (by omega) c1 c2
  rw [divF_eq, modM v u (by omega), divM v u (by omega), modM v' u' (by omega), divM v' u' (by omega)]
  rw [ite_eq_right h]
  refine Bnd.mk (dv_lt h1 (Nat.sub_le _ _)) (by rw [e]; exact a1) ?_
  rw [e, ← neg_mul, ← neg_div]; exact b1
theorem fwd_min {X Y : ℕ} {x y : ℝ} (hx : Enc X x) (hy : Enc Y y) :
    Bnd (mn (X % P192) (Y % P192) + mx (X / P192) (Y / P192) * P192) (Min.min x y) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hy.ends
  rw [modM v u (by omega), divM v u (by omega), modM v' u' (by omega), divM v' u' (by omega)]
  have a := mn_le v v'
  have b := le_mx u u'
  have b1 : (u : ℝ) ≤ mx u u' := by exact_mod_cast b.1
  have b2 : (u' : ℝ) ≤ mx u u' := by exact_mod_cast b.2
  refine Bnd.mk (by omega) ?_ ?_
  · have m1 := min_le_left x y
    have m2 := min_le_right x y
    unfold mn; rw [recBool]; split_ifs <;> linarith
  · rcases min_choice x y with h | h <;> rw [h] <;> linarith
theorem fwd_row {X : ℕ} {x : ℝ} (hx : Enc X x) (h : 0 ≤ x) : Bnd (rowF X) x := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hx.ends
  rw [rowF_eq, modM v u (by omega), divM v u (by omega)]
  split_ifs with g
  · exact Bnd.mk (by omega) h5 h6
  · have e : v + P242 = v + P50 * P192 := by norm_num
    rw [e]; exact Bnd.mk (by omega) h5 (by push_cast; linarith)

/-! Registers and coefficients. -/

/-- The registers `xs`, the last one first, lie in the intervals of `Z`. -/
def EncL : ℕ → List ℝ → Prop
  | _, [] => True
  | Z, x :: xs => Enc (Z % P384) x ∧ EncL (Z / P384) xs
/-- `x` is the place of a register with the value `a`. -/
def At (xs : List ℝ) (x : ℕ) (a : ℝ) : Prop := ∃ k, x = 384 * k ∧ xs[k]? = some a
set_option exponentiation.threshold 400 in
theorem EncL.look {xs : List ℝ} {x : ℕ} {a : ℝ} (h : At xs x a) {Z : ℕ} (hZ : EncL Z xs) : Enc (Z / 2 ^ x % P384) a := by
  obtain ⟨k, rfl, h⟩ := h
  induction k generalizing Z xs with
  | zero => cases xs with
    | nil => simp at h
    | cons b xs => simp at h; subst h; simpa using hZ.1
  | succ k ih => cases xs with
    | nil => simp at h
    | cons b xs =>
      have := ih hZ.2 (by simpa using h)
      rwa [Nat.div_div_eq_div_mul, ← p384, ← pow_add, show 384 + 384 * k = 384 * (k + 1) by ring] at this
theorem EncL.cons {xs : List ℝ} {Z z : ℕ} {x : ℝ} (hZ : EncL Z xs) (hz : Enc z x) : EncL (z + Z * P384) (x :: xs) := by
  have : z < P384 := by have := hz.1; have := hz.2.1; omega
  exact ⟨by rwa [show (z + Z * P384) % P384 = z by omega], by rwa [show (z + Z * P384) / P384 = Z by omega]⟩

def pack : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t :: l => t.1 + t.2 * P192 + pack l * P384
def dot : List (ℕ × ℕ) → List ℝ → ℝ
  | t :: l, x :: xs => ((t.1 : ℝ) - t.2) * (x * P24) + dot l xs
  | _, _ => 0
/-- `W` holds coefficients, all at most `e`, and `c` is the linear combination of the registers with them. -/
def Coef (e : ℕ) (xs : List ℝ) (W : ℕ) (c : ℝ) : Prop :=
  ∃ l : List (ℕ × ℕ), l.length = xs.length ∧ W = pack l ∧ (∀ t ∈ l, t.1 ≤ e ∧ t.2 ≤ e) ∧ c = dot l xs
theorem Coef.zero (e : ℕ) (xs : List ℝ) : Coef e xs 0 0 := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    refine ⟨(0, 0) :: l, by simp [h1], by simp [pack, ← h2], ?_, by simp [dot, ← h4]⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp
    · exact h3 t ht
theorem Coef.head {e : ℕ} {x : ℝ} {xs : List ℝ} {W : ℕ} {c : ℝ} (h : Coef e (x :: xs) W c) (he : e < P192) :
    W % P192 ≤ e ∧ W / P192 % P192 ≤ e ∧ Coef e xs (W / P384) (c - (((W % P192 : ℕ) : ℝ) - (W / P192 % P192 : ℕ)) * (x * P24)) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  cases l with
  | nil => simp at h1
  | cons t l =>
    obtain ⟨p, q⟩ := t
    have k := h3 (p, q) (by simp)
    simp only [pack] at h2 k
    obtain ⟨d1, d2, d3⟩ := dig3 (A := p) (B := q) (pack l) (by omega) (by omega)
    rw [h2, d1, d2, d3]
    exact ⟨k.1, k.2, l, by simpa using h1, rfl, fun t ht => h3 t (by simp [ht]), by rw [h4]; simp [dot]⟩
theorem Coef.add {e : ℕ} {xs : List ℝ} {W : ℕ} {c : ℝ} (h : Coef e xs W c) {x : ℕ} {a : ℝ} (ha : At xs x a) {P s t : ℕ} (hP : P = s + t * P192)
    (hs : s ≤ P176) (ht : t ≤ P176) : Coef (e + P176) xs (W + P * 2 ^ x) (c + ((s : ℝ) - t) * (a * P24)) := by
  obtain ⟨k, rfl, ha⟩ := ha
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  subst hP
  induction k generalizing l xs W c with
  | zero => cases xs with
    | nil => simp at ha
    | cons b xs => cases l with
      | nil => simp at h1
      | cons r l =>
        simp at ha; subst ha
        refine ⟨(r.1 + s, r.2 + t) :: l, by simpa using h1, by simp only [pack] at h2 ⊢; rw [h2]; ring, ?_, by rw [h4]; simp only [dot]; push_cast; ring⟩
        intro r' hr
        have k := h3 r (by simp)
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨by simp only; omega, by simp only; omega⟩
        · have := h3 r' (by simp [hr]); omega
  | succ k ih => cases xs with
    | nil => simp at ha
    | cons b xs => cases l with
      | nil => simp at h1
      | cons r l =>
        obtain ⟨l', g1, g2, g3, g4⟩ := ih (xs := xs) (W := pack l) (c := dot l xs) (by simpa using ha) l (by simpa using h1) rfl
          (fun t ht => h3 t (by simp [ht])) rfl
        refine ⟨r :: l', by simp [g1], ?_, ?_, by rw [h4]; simp only [dot]; rw [← g4]; ring⟩
        · simp only [pack] at h2 ⊢
          rw [h2, ← g2, show 384 * (k + 1) = 384 * k + 384 by ring, pow_add, p384]; ring
        · intro r' hr
          rcases List.mem_cons.1 hr with rfl | hr
          · have := h3 r' (by simp); omega
          · exact g3 r' hr


/-! The backward step. -/

/-- What a run returns: `0 ≤ b - 2³⁰⁰ + n 2⁷⁶ +` a linear combination of the registers. -/
structure Claim (n : ℕ) (xs : List ℝ) (r : St) : Prop where
  out : ∃ c, Coef (n * P177) xs r.W c ∧ 0 ≤ (r.b : ℝ) - P300 + n * P76 + c
theorem Claim.fail (n : ℕ) (xs : List ℝ) : Claim n xs fail :=
  ⟨0, Coef.zero _ _, by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; unfold EmptyBoxCertificate.fail; push_cast; linarith⟩
theorem Claim.absurd {n : ℕ} {xs : List ℝ} {r : St} (h : False) : Claim n xs r := h.elim

theorem run_go {n z Z : ℕ} {r : ℝ} {xs : List ℝ} {ih : ℕ → St} {k : ℕ → ℕ → ℕ → ℕ → St} (hn : n ≤ P14) (hz : z ≤ WORDMAX → Bnd z r) (hZ : EncL Z xs)
    (hi : ∀ Z', EncL Z' (r :: xs) → Claim n (r :: xs) (ih Z'))
    (hk : Enc z r → ∀ (W b p q : ℕ) (c : ℝ), Coef (n * P177) xs W c → p ≤ P125 → q ≤ P125 →
      0 ≤ (b : ℝ) - P300 + n * P76 + ((p : ℝ) - q) * (r * P24) + c → Claim (n + 1) xs (k W b p q)) : Claim (n + 1) xs (go z Z ih k) := by
  unfold go
  simp only [recBool, nble, nmod, nshr, nshl, nadd, p192, p384]
  split_ifs with h1 h2 h3 h4
  · have he : Enc z r := ⟨h1, by omega, (hz h2).1, (hz h2).2⟩
    have c := hi _ (hZ.cons he)
    generalize ih (z + Z * P384) = R at c h3 h4 ⊢
    cases R with
    | mk W b =>
      obtain ⟨c, c1, c2⟩ := c.out
      obtain ⟨d1, d2, d3⟩ := c1.head (by omega)
      exact hk he _ _ _ _ _ d3 h3 h4 (by linarith)
  all_goals exact Claim.fail _ _

/-- Two changes of coefficients. -/
theorem Claim.two {n W b b' x y P Q s t s' t' : ℕ} {xs : List ℝ} {A B c e : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x A) (hy : At xs y B)
    (hP : P = s + t * P192) (hQ : Q = s' + t' * P192) (h1 : s ≤ P176) (h2 : t ≤ P176) (h3 : s' ≤ P176) (h4 : t' ≤ P176)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + e + c)
    (hb : b + e ≤ (b' : ℝ) + P76 + ((s : ℝ) - t) * (A * P24) + ((s' : ℝ) - t') * (B * P24)) :
    Claim (n + 1) xs (.mk (W + P * 2 ^ x + Q * 2 ^ y) b') := by
  have k := (hW.add hx hP h1 h2).add hy hQ h3 h4
  refine ⟨_, by convert k using 1; ring, ?_⟩
  push_cast; linarith
theorem Claim.one {n W b b' x P s t : ℕ} {xs : List ℝ} {A c e : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x A)
    (hP : P = s + t * P192) (h1 : s ≤ P176) (h2 : t ≤ P176) (h : 0 ≤ (b : ℝ) - P300 + n * P76 + e + c)
    (hb : b + e ≤ (b' : ℝ) + P76 + ((s : ℝ) - t) * (A * P24)) : Claim (n + 1) xs (.mk (W + P * 2 ^ x) b') := by
  have k := Claim.two (Q := 0) (s' := 0) (t' := 0) hW hx hx hP (by norm_num) h1 h2 (by norm_num) (by norm_num) h (b' := b') (by push_cast; linarith)
  simpa using k
/-- The two estimates for a product. -/
theorem prod_le {A B v u v' u' : ℝ} (h5 : A ≤ v - P50) (h6 : -A ≤ u - P50) (k5 : B ≤ v' - P50) (k6 : -B ≤ u' - P50) :
    2 * (A * B) ≤ (v' - u') * A + (v - u) * B + (v * u' + u * v' + P101 - P50 * (v + v' + (u + u'))) := by
  have a := mul_nonneg (by linarith : 0 ≤ A + (u - P50)) (by linarith : 0 ≤ v' - P50 - B)
  have b := mul_nonneg (by linarith : 0 ≤ v - P50 - A) (by linarith : 0 ≤ B + (u' - P50))
  linarith
theorem le_prod {A B v u v' u' : ℝ} (h5 : A ≤ v - P50) (h6 : -A ≤ u - P50) (k5 : B ≤ v' - P50) (k6 : -B ≤ u' - P50) :
    -(2 * (A * B)) ≤ -((v' - u') * A) - (v - u) * B + (v * v' + u * u' + P101 - P50 * (v + v' + (u + u'))) := by
  have a := mul_nonneg (by linarith : 0 ≤ A + (u - P50)) (by linarith : 0 ≤ B + (u' - P50))
  have b := mul_nonneg (by linarith : 0 ≤ v - P50 - A) (by linarith : 0 ≤ v' - P50 - B)
  linarith
theorem bd_ge {b m c v u : ℕ} (h : v < P192) : (b : ℝ) + m * (c + P101 - P50 * (v + u)) ≤ (bd b m c (v + u * P192) : ℕ) := by
  unfold bd; simp only [nadd, nsub, nmul, nmod, nshr, p192]; rw [modM v u h, divM v u h]
  have := sub_ge (b + m * (c + P101)) (m * (P50 * (v + u)))
  push_cast at this ⊢; linarith
theorem mul_small {m v : ℕ} (hm : m ≤ P125) (hv : v ≤ ENDMAX) : m * v ≤ P176 := le_trans (Nat.mul_le_mul hm hv) (by norm_num)
/-- The remainder of a division, times a register. -/
theorem rem_le {d s : ℕ} {R : ℝ} (h0 : 0 < s) (h1 : R ≤ P48) (h2 : -R ≤ P48) :
    (d : ℝ) * R ≤ ((d / s : ℕ) : ℝ) * (s * R) + s * P48 ∧ -((d : ℝ) * R) ≤ -(((d / s : ℕ) : ℝ) * (s * R)) + s * P48 := by
  have a := div_le d s
  have b := lt_div d s h0
  have p := mul_nonneg (by linarith : (0 : ℝ) ≤ d - ((d / s : ℕ) : ℝ) * s) (by linarith : 0 ≤ P48 - R)
  have q := mul_nonneg (by linarith : (0 : ℝ) ≤ d - ((d / s : ℕ) : ℝ) * s) (by linarith : 0 ≤ P48 + R)
  constructor <;> nlinarith

theorem back_mulU {n W b x y X Y d : ℕ} {xs : List ℝ} {a a' c R : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x a) (hy : At xs y a')
    (hX : Enc X a) (hY : Enc Y a') (hR : R * P24 = (a * P24) * (a' * P24)) (r1 : R ≤ P48) (r2 : -R ≤ P48) (hd : d ≤ P125)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + d * R + c) : Claim (n + 1) xs (mulU x y W b X Y (d / 33554432)) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hX.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hY.ends
  obtain ⟨d1, d2, d3⟩ := digits h1 h2 k1 k2
  have e : v + u * P192 + (v' + u' * P192) = (v + v') + (u + u') * P192 := by ring
  unfold mulU
  simp only [nadd, nmul, nmod, nshl, nshr, p192]
  rw [d2, e]
  have q := (rem_le (d := d) (s := 33554432) (by norm_num) r1 r2).1
  have p := prod_le h5 h6 k5 k6
  have hm : d / 33554432 ≤ P125 := le_trans (Nat.div_le_self _ _) hd
  generalize d / 33554432 = m at *
  have g := bd_ge (b := b) (m := m) (c := v * u' + u * v') (v := v + v') (u := u + u') (by omega)
  refine Claim.two (s := m * v') (t := m * u') (s' := m * v) (t' := m * u) hW hx hy (by ring) (by ring) (mul_small hm k1) (mul_small hm k2)
    (mul_small hm h1) (mul_small hm h2) h ?_
  have := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) m)
  generalize bd b m (v * u' + u * v') (v + v' + (u + u') * P192) = b' at *
  push_cast at g q ⊢
  have e2 : (m : ℝ) * (33554432 * R) = m * (2 * (a * P24 * (a' * P24))) := by rw [← hR]; ring
  rw [e2] at q
  linarith
theorem back_mulV {n W b x y X Y d : ℕ} {xs : List ℝ} {a a' c R : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x a) (hy : At xs y a')
    (hX : Enc X a) (hY : Enc Y a') (hR : R * P24 = (a * P24) * (a' * P24)) (r1 : R ≤ P48) (r2 : -R ≤ P48) (hd : d ≤ P125)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + -(d * R) + c) : Claim (n + 1) xs (mulV x y W b X Y (d / 33554432)) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hX.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hY.ends
  obtain ⟨d1, d2, d3⟩ := digits h1 h2 k1 k2
  have e : v + u * P192 + (v' + u' * P192) = (v + v') + (u + u') * P192 := by ring
  unfold mulV swp
  simp only [nadd, nmul, nmod, nshl, nshr, p192, p384]
  rw [d1, d3, e, modM v u (by omega), divM v u (by omega), modM v' u' (by omega), divM v' u' (by omega)]
  have q := (rem_le (d := d) (s := 33554432) (by norm_num) r1 r2).2
  have p := le_prod h5 h6 k5 k6
  have hm : d / 33554432 ≤ P125 := le_trans (Nat.div_le_self _ _) hd
  generalize d / 33554432 = m at *
  have g := bd_ge (b := b) (m := m) (c := v * v' + u * u') (v := v + v') (u := u + u') (by omega)
  refine Claim.two (s := m * u') (t := m * v') (s' := m * u) (t' := m * v) hW hx hy (by ring) (by ring) (mul_small hm k2) (mul_small hm k1)
    (mul_small hm h2) (mul_small hm h1) h ?_
  have := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) m)
  generalize bd b m (v * v' + u * u') (v + v' + (u + u') * P192) = b' at *
  push_cast at g q ⊢
  have e2 : (m : ℝ) * (33554432 * R) = m * (2 * (a * P24 * (a' * P24))) := by rw [← hR]; ring
  rw [e2] at q
  linarith
/-- `z = x / y`: `Y` is the word of the divisor. -/
theorem back_divU {n W b x y z Y d : ℕ} {xs : List ℝ} {a a' c r : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x a) (hy : At xs y a')
    (hz : Enc z r) (hY : Enc Y a') (hR : (a' * P24) * (r * P24) = (a * P24) * P24) (hs : 0 < Y % P192 - Y / P192) (hd : d ≤ P125)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + d * (r * P24) + c) :
    Claim (n + 1) xs (divU x y W b z Y (Y % P192 - Y / P192) (d / (Y % P192 - Y / P192))) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hz.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hY.ends
  obtain ⟨d1, d2, d3⟩ := digits k1 k2 h1 h2
  have e : v' + u' * P192 + (v + u * P192) = (v' + v) + (u' + u) * P192 := by ring
  rw [modM v' u' (by omega), divM v' u' (by omega)] at hs ⊢
  have h1' : (v : ℝ) ≤ ENDMAX := by exact_mod_cast h1
  have h2' : (u : ℝ) ≤ ENDMAX := by exact_mod_cast h2
  have q := (rem_le (d := d) hs (by linarith : r * P24 ≤ P48) (by linarith)).1
  have hs' : ((v' - u' : ℕ) : ℝ) = v' - u' := Nat.cast_sub (by omega)
  have p := le_prod k5 k6 h5 h6
  have hm : d / (v' - u') ≤ P125 := le_trans (Nat.div_le_self _ _) hd
  unfold divU swp
  simp only [nadd, nmul, nmod, nshl, nshr, p192, p384, p25, p48]
  rw [d1, d3, e, modM v u (by omega), divM v u (by omega)]
  generalize d / (v' - u') = m at *
  have g := bd_ge (b := b) (m := m) (c := v' * v + u' * u) (v := v' + v) (u := u' + u) (by omega)
  refine Claim.two (s := m * 33554432) (t := 0) (s' := m * u) (t' := m * v) hW hx hy (by ring) (by ring)
    (le_trans (Nat.mul_le_mul_right _ hm) (by norm_num)) (by norm_num) (mul_small hm h2) (mul_small hm h1) h ?_
  have := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) m)
  generalize bd b m (v' * v + u' * u) (v' + v + (u' + u) * P192) = b' at *
  rw [hs'] at q
  rw [Nat.cast_add, Nat.cast_mul (v' - u'), hs']
  push_cast at g q ⊢
  rw [hR] at this
  linarith
theorem back_divV {n W b x y z Y d : ℕ} {xs : List ℝ} {a a' c r : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x a) (hy : At xs y a')
    (hz : Enc z r) (hY : Enc Y a') (hR : (a' * P24) * (r * P24) = (a * P24) * P24) (hs : 0 < Y % P192 - Y / P192) (hd : d ≤ P125)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + -(d * (r * P24)) + c) :
    Claim (n + 1) xs (divV x y W b z Y (Y % P192 - Y / P192) (d / (Y % P192 - Y / P192))) := by
  obtain ⟨v, u, rfl, h1, h2, h3, h4, h5, h6⟩ := hz.ends
  obtain ⟨v', u', rfl, k1, k2, k3, k4, k5, k6⟩ := hY.ends
  obtain ⟨d1, d2, d3⟩ := digits k1 k2 h1 h2
  have e : v' + u' * P192 + (v + u * P192) = (v' + v) + (u' + u) * P192 := by ring
  rw [modM v' u' (by omega), divM v' u' (by omega)] at hs ⊢
  have h1' : (v : ℝ) ≤ ENDMAX := by exact_mod_cast h1
  have h2' : (u : ℝ) ≤ ENDMAX := by exact_mod_cast h2
  have q := (rem_le (d := d) hs (by linarith : r * P24 ≤ P48) (by linarith)).2
  have hs' : ((v' - u' : ℕ) : ℝ) = v' - u' := Nat.cast_sub (by omega)
  have p := prod_le k5 k6 h5 h6
  have hm : d / (v' - u') ≤ P125 := le_trans (Nat.div_le_self _ _) hd
  unfold divV
  simp only [nadd, nmul, nmod, nshl, nshr, p192, p217, p48]
  rw [d2, e]
  generalize d / (v' - u') = m at *
  have g := bd_ge (b := b) (m := m) (c := v' * u + u' * v) (v := v' + v) (u := u' + u) (by omega)
  refine Claim.two (s := 0) (t := m * 33554432) (s' := m * v) (t' := m * u) hW hx hy (by ring) (by ring) (by norm_num)
    (le_trans (Nat.mul_le_mul_right _ hm) (by norm_num)) (mul_small hm h1) (mul_small hm h2) h ?_
  have := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) m)
  generalize bd b m (v' * u + u' * v) (v' + v + (u' + u) * P192) = b' at *
  rw [hs'] at q
  rw [Nat.cast_add, Nat.cast_mul (v' - u'), hs']
  push_cast at g q ⊢
  rw [hR] at this
  linarith
theorem back_min {n W b x p q v u' : ℕ} {xs : List ℝ} {a A B c r : ℝ} (hW : Coef (n * P177) xs W c) (hx : At xs x a) (hA : A = a * P24)
    (h5 : A ≤ v - P50) (k6 : -B ≤ u' - P50) (r1 : r ≤ A) (r2 : r = A ∨ r = B) (hp : p ≤ P125) (hq : q ≤ P125)
    (h : 0 ≤ (b : ℝ) - P300 + n * P76 + ((p : ℝ) - q) * r + c) : Claim (n + 1) xs (minU x W b p q (v + u')) := by
  unfold minU
  simp only [nadd, nmul, nsub, nshl, p192]
  have s := sub_ge (v + u') P51
  have s0 : (0 : ℝ) ≤ ((v + u' - P51 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine Claim.one hW hx rfl (le_trans hp (by norm_num)) (le_trans hq (by norm_num)) h ?_
  have k : A - r ≤ ((v + u' - P51 : ℕ) : ℝ) := by
    push_cast at s; rcases r2 with rfl | rfl <;> linarith
  have k1 := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) (q - p))
  have k2 := mul_nonneg (by linarith [sub_ge q p] : (0 : ℝ) ≤ ((q - p : ℕ) : ℝ) - (q - p)) (by linarith : 0 ≤ A - r)
  generalize v + u' - P51 = t at *
  generalize q - p = d at *
  rw [← hA]; push_cast; linarith


/-! A run of a program. -/

theorem Enc.small {w : ℕ} {x : ℝ} (h : Enc w x) : x * P24 ≤ P48 ∧ -(x * P24) ≤ P48 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : ((w % P192 : ℕ) : ℝ) ≤ ENDMAX := by exact_mod_cast h1
  have h2 : ((w / P192 : ℕ) : ℝ) ≤ ENDMAX := by exact_mod_cast h2
  constructor <;> linarith
theorem Coef.mono {e e' : ℕ} {xs : List ℝ} {W : ℕ} {c : ℝ} (h : Coef e xs W c) (k : e ≤ e') : Coef e' xs W c := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, fun t ht => ⟨(h3 t ht).1.trans k, (h3 t ht).2.trans k⟩, h4⟩
/-- The instruction `o` puts the value `r` into the new register, and what it assumes is true. -/
inductive Exec (xs : List ℝ) : Op → ℝ → Prop where
  | add {x y a b r} (hx : At xs x a) (hy : At xs y b) (hr : r = a + b) : Exec xs (.add x y) r
  | sub {x y a b r} (hx : At xs x a) (hy : At xs y b) (hr : r = a - b) : Exec xs (.sub x y) r
  | mul {x y a b r} (hx : At xs x a) (hy : At xs y b) (hr : r = a * b) : Exec xs (.mul x y) r
  | div {x y a b r} (hx : At xs x a) (hy : At xs y b) (hr : r = a / b) : Exec xs (.div x y) r
  | min {x y a b r} (hx : At xs x a) (hy : At xs y b) (hr : r = Min.min a b) : Exec xs (.min x y) r
  | cst {w r} (h : Enc w r) : Exec xs (.cst w) r
  | row {x a} (hx : At xs x a) (h : 0 ≤ a) : Exec xs (.row x) a
  | grow {x g a c} (hx : At xs x a) (hg : At xs g c) (h : 0 < c → 0 ≤ a) : Exec xs (.grow x g) a
inductive Valid : List Op → List ℝ → Prop where
  | nil {xs} : Valid [] xs
  | cons {o l r xs} (h : Exec xs o r) (t : Valid l (r :: xs)) : Valid (o :: l) xs

section
variable {n Z L : ℕ} {xs : List ℝ} {F : ℕ → ℕ → St} {x y g : ℕ} {a b c r : ℝ}
theorem small_le {p : ℕ} (h : p ≤ P125) : p ≤ P176 := le_trans h (by norm_num)
theorem run_add (hx : At xs x a) (hy : At xs y b) (hr : r = a + b) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rAdd x y F Z L) := by
  unfold rAdd
  simp only [nadd, nsub, nmod, nshr, nshl, p192]
  have hz := fwd_add (hZ.look hx) (hZ.look hy)
  rw [← hr] at hz
  generalize Z / 2 ^ x % P384 + Z / 2 ^ y % P384 - ONES = z at *
  refine run_go hn (fun _ => hz) hZ (fun Z' h => ih Z' L h) fun _ W b p q c hW hp hq h => ?_
  exact Claim.two hW hx hy rfl rfl (small_le hp) (small_le hq) (small_le hp) (small_le hq) h (by rw [hr]; linarith)
theorem run_sub (hx : At xs x a) (hy : At xs y b) (hr : r = a - b) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rSub x y F Z L) := by
  unfold rSub swp
  simp only [nadd, nsub, nmod, nshr, nshl, p192]
  have hz := fwd_add (hZ.look hx) (enc_swap (hZ.look hy))
  rw [← sub_eq_add_neg, ← hr] at hz
  generalize Z / 2 ^ x % P384 + (Z / 2 ^ y % P384 / P192 + Z / 2 ^ y % P384 % P192 * P192) - ONES = z at *
  refine run_go hn (fun _ => hz) hZ (fun Z' h => ih Z' L h)
    fun _ W b p q c hW hp hq h => ?_
  exact Claim.two hW hx hy rfl rfl (small_le hp) (small_le hq) (small_le hq) (small_le hp) h (by rw [hr]; linarith)
theorem run_mul (hx : At xs x a) (hy : At xs y b) (hr : r = a * b) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rMul x y F Z L) := by
  unfold rMul rMul'
  simp only [recBool, nble, nsub, nmod, nshr, p25]
  refine run_go hn (fun _ => hr ▸ fwd_mul (hZ.look hx) (hZ.look hy)) hZ (fun Z' h => ih Z' L h) fun hz W b' p q c hW hp hq h => ?_
  obtain ⟨r1, r2⟩ := hz.small
  split_ifs with hs
  · exact back_mulU hW hx hy (hZ.look hx) (hZ.look hy) (by rw [hr]; ring) r1 r2 (by omega) (by rw [Nat.cast_sub hs]; linarith)
  · exact back_mulV hW hx hy (hZ.look hx) (hZ.look hy) (by rw [hr]; ring) r1 r2 (by omega) (by rw [Nat.cast_sub (by omega)]; linarith)
theorem run_div (hx : At xs x a) (hy : At xs y b) (hr : r = a / b) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rDiv x y F Z L) := by
  unfold rDiv rDiv'
  simp only [recBool, nble, nsub, nmod, nshr, ndiv, p192]
  have hY := hZ.look hy
  refine run_go hn (fun hz => ?_) hZ (fun Z' h => ih Z' L h) fun hz W b' p q c hW hp hq h => ?_
  · rw [hr]; refine fwd_div (hZ.look hx) hY fun h => ?_
    rw [divF_eq, ite_eq_left h] at hz; norm_num at hz
  have h0 : ¬ P50 ≤ Z / 2 ^ y % P384 / P192 := fun h => by
    have := hz.2.1; rw [divF_eq, ite_eq_left h] at this; norm_num at this
  obtain ⟨-, -, y1, y2⟩ := id hY
  generalize Z / 2 ^ y % P384 = Y at *
  have h0' : ((Y / P192 : ℕ) : ℝ) < P50 := by exact_mod_cast not_le.1 h0
  have b0 : 0 < b := by by_contra hb; have := not_lt.1 hb; linarith
  have h1 : (P50 : ℝ) < (Y % P192 : ℕ) := by linarith
  have h1 : P50 < Y % P192 := by exact_mod_cast h1
  have hR : (b * P24) * (r * P24) = (a * P24) * P24 := by
    rw [hr]
    have : b * (a / b) = a := mul_div_cancel₀ a b0.ne'
    calc (b * P24) * (a / b * P24) = (b * (a / b)) * P24 * P24 := by ring
      _ = _ := by rw [this]
  split_ifs with hs
  · exact back_divU hW hx hy hz hY hR (by omega) (by omega) (by rw [Nat.cast_sub hs]; linarith)
  · exact back_divV hW hx hy hz hY hR (by omega) (by omega) (by rw [Nat.cast_sub (by omega)]; linarith)
theorem run_min (hx : At xs x a) (hy : At xs y b) (hr : r = Min.min a b) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rMin x y F Z L) := by
  unfold rMin rMin'
  simp only [recBool, nble, nadd, nmod, nshr, nshl, p192]
  have hX := hZ.look hx
  have hY := hZ.look hy
  refine run_go hn (fun _ => hr ▸ fwd_min hX hY) hZ (fun Z' h => ih Z' L h) fun _ W b' p q c hW hp hq h => ?_
  subst hr
  have m1 := min_le_left a b
  have m2 := min_le_right a b
  split_ifs with hs
  · refine back_min (A := a * P24) (B := b * P24) hW hx rfl hX.2.2.1 hY.2.2.2 (by linarith) ?_ hp hq h
    rcases min_choice a b with h | h <;> rw [h] <;> simp
  · refine back_min (A := b * P24) (B := a * P24) hW hy rfl hY.2.2.1 hX.2.2.2 (by linarith) ?_ hp hq h
    rcases min_choice a b with h | h <;> rw [h] <;> simp
theorem run_cst {w : ℕ} (hw : Enc w r) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (rCst w F Z L) := by
  unfold rCst
  simp only [nadd, nsub, nmul, nmod, nshr, p192]
  refine run_go hn (fun _ => ⟨hw.2.2.1, hw.2.2.2⟩) hZ (fun Z' h => ih Z' L h) fun _ W b p q c hW hp hq h => ?_
  refine ⟨c, hW.mono (Nat.mul_le_mul_right _ (Nat.le_succ n)), ?_⟩
  have s := sub_ge (b + (p * (w % P192) + q * (w / P192))) (P50 * (p + q))
  have k1 := mul_le_mul_of_nonneg_left hw.2.2.1 (Nat.cast_nonneg (α := ℝ) p)
  have k2 := mul_le_mul_of_nonneg_left hw.2.2.2 (Nat.cast_nonneg (α := ℝ) q)
  generalize w % P192 = v at *
  generalize w / P192 = u at *
  generalize b + (p * v + q * u) - P50 * (p + q) = b' at *
  push_cast at s ⊢
  linarith
theorem run_row (hx : At xs x a) (h0 : 0 ≤ a) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (a :: xs) → Claim n (a :: xs) (F Z' L')) : Claim (n + 1) xs (rRow x F Z L) := by
  unfold rRow rRow'
  simp only [recBool, nble, nadd, nmod, nshr, nshl, p192, p80]
  have hX := hZ.look hx
  split_ifs with hs
  · refine run_go hn (fun _ => fwd_row hX h0) hZ (fun Z' h => ih Z' _ h) fun _ W b p q c hW hp hq h => ?_
    have hl : L % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
    generalize L % 4096 = l at *
    refine Claim.one hW hx rfl (by omega) (small_le hq) h ?_
    have : 0 ≤ (l : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) h0
    push_cast; linarith
  · have h1 := hX.2.2.1
    have : ((Z / 2 ^ x % P384 % P192 : ℕ) : ℝ) < P50 := by exact_mod_cast not_le.1 hs
    exact Claim.absurd (by linarith)
theorem run_grow (hx : At xs x a) (hg : At xs g c) (h0 : 0 < c → 0 ≤ a) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (a :: xs) → Claim n (a :: xs) (F Z' L')) : Claim (n + 1) xs (rGrow x g F Z L) := by
  have e : rGrow x g F Z L = if P50 ≤ Z / 2 ^ g % P384 / P192 then fail else rRow x F Z L := by
    unfold rGrow rRow; simp only [recBool, nble, nmod, nshr, p192]
  rw [e]
  split_ifs with hs
  · exact Claim.fail _ _
  · refine run_row hx (h0 ?_) hn hZ ih
    have h1 := (hZ.look hg).2.2.2
    have : ((Z / 2 ^ g % P384 / P192 : ℕ) : ℝ) < P50 := by exact_mod_cast not_le.1 hs
    by_contra hb; have := not_lt.1 hb; linarith
end
/-- What an instruction does with the rest `F` of the program. -/
noncomputable def exec (o : Op) : (ℕ → ℕ → St) → ℕ → ℕ → St :=
  Op.rec (motive := fun _ => (ℕ → ℕ → St) → ℕ → ℕ → St) rAdd rSub rMul rDiv rMin rCst rRow rGrow o
theorem exec_sound {n Z L : ℕ} {xs : List ℝ} {F : ℕ → ℕ → St} {o : Op} {r : ℝ} (h : Exec xs o r) (hn : n ≤ P14) (hZ : EncL Z xs)
    (ih : ∀ Z' L', EncL Z' (r :: xs) → Claim n (r :: xs) (F Z' L')) : Claim (n + 1) xs (exec o F Z L) := by
  cases h with
  | add hx hy hr => exact run_add hx hy hr hn hZ ih
  | sub hx hy hr => exact run_sub hx hy hr hn hZ ih
  | mul hx hy hr => exact run_mul hx hy hr hn hZ ih
  | div hx hy hr => exact run_div hx hy hr hn hZ ih
  | min hx hy hr => exact run_min hx hy hr hn hZ ih
  | cst hw => exact run_cst hw hn hZ ih
  | row hx h0 => exact run_row hx h0 hn hZ ih
  | grow hx hg h0 => exact run_grow hx hg h0 hn hZ ih
/-- The bound that a program computes is true. -/
theorem run_sound {l : List Op} {xs : List ℝ} (h : Valid l xs) (hn : l.length ≤ P14) : ∀ Z L, EncL Z xs → Claim l.length xs (run l Z L) := by
  induction h with
  | nil => intro Z L _; exact ⟨0, Coef.zero _ _, by simp [run]⟩
  | @cons o l r xs h t ih =>
    intro Z L hZ
    have hl : l.length ≤ P14 := by simp at hn; omega
    exact exec_sound h hl hZ (ih hl)

/-! The new box, and cuts. -/

theorem top_succ (n W X b : ℕ) : top (n + 1) W X b = top n (W / P384) (X / P384) (if W / P192 % P192 ≤ W % P192 then
    b + (W % P192 - W / P192 % P192) * (X % P192) - (W % P192 - W / P192 % P192) * P50
    else b + (W / P192 % P192 - W % P192) * (X / P192 % P192) - (W / P192 % P192 - W % P192) * P50) := by
  have : top (n + 1) W X b = top n (Nat.shiftRight W 384) (Nat.shiftRight X 384) _ := rfl
  rw [this]; simp only [recBool, nble, nadd, nsub, nmul, nmod, nshr, p192, p384]
theorem cutBox_succ (V n W X : ℕ) : cutBox V (n + 1) W X = cutBox V n (W / P384) (X / P384) * P384 +
    (if W % P192 ≤ W / P192 % P192 then if W / P192 % P192 ≤ W % P192 then X % P384 else
      mn (X % P384 % P192) (V / (W / P192 % P192 - W % P192) + P51_1 - X % P384 / P192) + X % P384 / P192 * P192
    else X % P384 % P192 + mn (X % P384 / P192) (V / (W % P192 - W / P192 % P192) + P51_1 - X % P384 % P192) * P192) := by
  have : cutBox V (n + 1) W X = Nat.add (Nat.shiftLeft (cutBox V n (Nat.shiftRight W 384) (Nat.shiftRight X 384)) 384) _ := rfl
  rw [this]; simp only [recBool, nble, nadd, nsub, ndiv, nmod, nshr, nshl, p192, p384]
/-- An end that is moved: `G` is the distance of the letter from the other end. -/
theorem new_end {V m v u : ℕ} {G A : ℝ} (hm : 0 < m) (hG : (m : ℝ) * G ≤ V) (h : -A ≤ u - P50) (e : G = v - P50 - A) :
    -A ≤ (mn u (V / m + P51_1 - v) : ℕ) - P50 := by
  have b := lt_div V m hm
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have g : G ≤ ((V / m : ℕ) : ℝ) + 1 := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) m0
    linarith
  have s := sub_ge (V / m + P51_1) v
  generalize V / m = k at *
  unfold mn; rw [recBool]; split_ifs
  · exact h
  · push_cast at s; linarith
theorem top_sound {e : ℕ} (he : e < P192) : ∀ (xs : List ℝ) (W X b : ℕ) (c : ℝ), Coef e xs W c → EncL X xs →
    ∃ g : ℝ, 0 ≤ g ∧ b + c + g ≤ top xs.length W X b ∧ ∀ V : ℕ, g ≤ V → EncL (cutBox V xs.length W X) xs := by
  intro xs
  induction xs with
  | nil =>
    intro W X b c hW _
    obtain ⟨l, h1, -, -, h4⟩ := hW
    refine ⟨0, le_rfl, ?_, fun _ _ => trivial⟩
    have : c = 0 := by rw [h4]; cases l <;> rfl
    rw [this]; show (b : ℝ) + 0 + 0 ≤ b; linarith
  | cons x xs ih =>
    intro W X b c hW hX
    obtain ⟨p1, q1, hW'⟩ := hW.head he
    obtain ⟨hx, hX'⟩ := hX
    obtain ⟨v, u, e1, h1, h2, h3, h4, h5, h6⟩ := hx.ends
    have e2 : X % P192 = v := by omega
    have e3 : X / P192 % P192 = u := by omega
    rw [List.length_cons]
    simp only [top_succ, cutBox_succ]
    rw [e1, e2, e3, modM v u (by omega), divM v u (by omega)]
    generalize W % P192 = p at *
    generalize W / P192 % P192 = q at *
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · simp only [ite_eq_right (by omega : ¬ q ≤ p), ite_eq_left hpq.le]
      obtain ⟨g, g0, g1, g2⟩ := ih _ _ (b + (q - p) * u - (q - p) * P50) _ hW' hX'
      have s := sub_ge (b + (q - p) * u) ((q - p) * P50)
      have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) (q - p)) (by linarith : 0 ≤ (u : ℝ) - P50 + x * P24)
      have c0 : ((q - p : ℕ) : ℝ) = q - p := Nat.cast_sub hpq.le
      refine ⟨g + ((q - p : ℕ) : ℝ) * ((u : ℝ) - P50 + x * P24), by linarith, ?_, fun V hV => ?_⟩
      · refine le_trans ?_ g1
        refine le_trans ?_ (add_le_add_left (add_le_add_left s _) _)
        push_cast; rw [c0]; linarith
      · rw [add_comm]
        have nn := new_end (V := V) (v := u) (u := v) (A := -(x * P24)) (by omega : 0 < q - p) (by linarith) (by linarith) rfl
        have l := (mn_le v (V / (q - p) + P51_1 - u)).1
        generalize mn v (V / (q - p) + P51_1 - u) = w at *
        refine (g2 V (by linarith)).cons ?_
        unfold Enc; rw [modM w u (by omega), divM w u (by omega)]
        exact ⟨by omega, h2, by linarith, h6⟩
    · simp only [ite_eq_left (le_refl p)]
      obtain ⟨g, g0, g1, g2⟩ := ih _ _ (b + (p - p) * v - (p - p) * P50) _ hW' hX'
      refine ⟨g, g0, ?_, fun V hV => ?_⟩
      · refine le_trans (le_of_eq ?_) g1
        simp
      · rw [add_comm, ← e1]; exact (g2 V hV).cons hx
    · simp only [ite_eq_left hpq.le, ite_eq_right (by omega : ¬ p ≤ q)]
      obtain ⟨g, g0, g1, g2⟩ := ih _ _ (b + (p - q) * v - (p - q) * P50) _ hW' hX'
      have s := sub_ge (b + (p - q) * v) ((p - q) * P50)
      have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) (p - q)) (by linarith : 0 ≤ (v : ℝ) - P50 - x * P24)
      have c0 : ((p - q : ℕ) : ℝ) = p - q := Nat.cast_sub hpq.le
      refine ⟨g + ((p - q : ℕ) : ℝ) * ((v : ℝ) - P50 - x * P24), by linarith, ?_, fun V hV => ?_⟩
      · refine le_trans ?_ g1
        refine le_trans ?_ (add_le_add_left (add_le_add_left s _) _)
        push_cast; rw [c0]; linarith
      · rw [add_comm]
        have nn := new_end (V := V) (v := v) (u := u) (A := x * P24) (by omega : 0 < p - q) (by linarith) h6 rfl
        have l := (mn_le u (V / (p - q) + P51_1 - v)).1
        generalize mn u (V / (p - q) + P51_1 - v) = w at *
        refine (g2 V (by linarith)).cons ?_
        unfold Enc; rw [modM v w (by omega), divM v w (by omega)]
        exact ⟨h1, by omega, h5, nn⟩
theorem half_zero (s : Bool) (X : ℕ) : half s 0 X = X / P384 * P384 + if s = true then
    X % P384 % P192 + (P51 - (X % P384 % P192 + P51 - X % P384 / P192) / 2) * P192 else
        (X % P384 % P192 + P51 - X % P384 / P192) / 2 + X % P384 / P192 * P192 := by
  have : half s 0 X = Nat.add (Nat.shiftLeft (Nat.shiftRight X 384) 384) _ := rfl
  rw [this]; simp only [recBool, nadd, nsub, ndiv, nmod, nshr, nshl, p192, p384]
theorem half_succ (s : Bool) (j X : ℕ) : half s (j + 1) X = half s j (X / P384) * P384 + X % P384 := by
  have : half s (j + 1) X = Nat.add (Nat.shiftLeft (half s j (Nat.shiftRight X 384)) 384) _ := rfl
  rw [this]; simp only [nadd, nmod, nshr, nshl, p384]
theorem half_sound {xs : List ℝ} : ∀ (j X : ℕ), EncL X xs → EncL (half false j X) xs ∨ EncL (half true j X) xs := by
  induction xs with
  | nil => intro _ _ _; exact Or.inl trivial
  | cons x xs ih =>
    intro j X hX
    obtain ⟨hx, hX'⟩ := hX
    cases j with
    | zero =>
      rw [half_zero, half_zero, ite_eq_right (by simp), ite_eq_left rfl]
      obtain ⟨v, u, e1, h1, h2, h3, h4, h5, h6⟩ := hx.ends
      rw [e1, modM v u (by omega), divM v u (by omega), add_comm, add_comm (X / P384 * P384)]
      have r1 : (v + P51 - u) / 2 ≤ ENDMAX := by omega
      have r2 : ENDMIN ≤ (v + P51 - u) / 2 := by omega
      generalize (v + P51 - u) / 2 = w at *
      rcases le_total (x * P24) (w - P50) with h | h
      · left
        refine hX'.cons ?_
        unfold Enc; rw [modM w u (by omega), divM w u (by omega)]
        exact ⟨r1, h2, h, h6⟩
      · right
        have s := sub_ge P51 w
        have r3 : P51 - w ≤ ENDMAX := by omega
        refine hX'.cons ?_
        generalize P51 - w = w' at *
        unfold Enc; rw [modM v w' (by omega), divM v w' (by omega)]
        refine ⟨h1, r3, h5, ?_⟩; push_cast at s; linarith
    | succ j =>
      rw [half_succ, half_succ, add_comm, add_comm (half true j _ * _)]
      rcases ih j _ hX' with h | h
      · exact Or.inl (h.cons hx)
      · exact Or.inr (h.cons hx)


/-! ### Systems -/

noncomputable def Gate.val (v : ℕ → ℝ) : Gate → ℝ
  | .const k => k | .add x y => v x + v y | .sub x y => v x - v y | .mul x y => v x * v y | .div x y => v x / v y | .min x y => Min.min (v x) (v y)
def Row.Holds (v : ℕ → ℝ) (w : Row) : Prop := (∀ g, w.guard = some g → 0 < v g) → 0 ≤ v w.reg
/-- `v` gives the values of the registers, computed by the gates, and satisfies the rows and the clauses. -/
structure Sys.Holds (S : Sys) (v : ℕ → ℝ) : Prop where
  gates : ∀ i g, S.gates[i]? = some g → v (S.nv + i) = g.val v
  rows : ∀ w ∈ S.rows, w.Holds v
  clauses : ∀ c ∈ S.clauses, ∃ i ∈ c, ∀ w ∈ S.alts.getD i [], w.Holds v
/-- The alternatives of the set `s` hold. -/
def Sys.State (S : Sys) (v : ℕ → ℝ) (s : ℕ) : Prop := ∀ i, s.testBit i = true → ∀ w ∈ S.alts.getD i [], w.Holds v
/-- The box `X` contains no solution for which the alternatives of the set `s` hold. -/
def Sys.Closed (S : Sys) (X s : ℕ) : Prop := ∀ v, S.Holds v → EncL X ((List.range S.nv).map v) → S.State v s → False

theorem avail_holds {S : Sys} {v : ℕ → ℝ} (hv : S.Holds v) {need : ℕ} (hs : S.State v need) : ∀ w ∈ S.avail need, w.Holds v := by
  intro w hw
  rcases List.mem_append.1 hw with h | h
  · exact hv.rows w h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    cases hb : need.testBit i with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; exact hs i hb w h
theorem place_at {ms : List ℕ} {v : ℕ → ℝ} {x r : ℕ} (h : place ms x r = true) : At (ms.map v) x (v r) := by
  unfold place at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  cases hm : ms[x / 384]? with
  | none => rw [hm] at h2; simp at h2
  | some a =>
    rw [hm] at h2
    have h2 : a = r := Nat.eq_of_beq_eq_true h2
    exact ⟨x / 384, h1.symm, by rw [List.getElem?_map, hm, h2]; rfl⟩
theorem row_of_any {av : List Row} {v : ℕ → ℝ} (ha : ∀ w ∈ av, w.Holds v) {r : ℕ} {g : Option ℕ} (h : av.any (·.fits r g) = true)
    (hg : ∀ c, g = some c → 0 < v c) : 0 ≤ v r := by
  obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
  obtain ⟨reg, guard⟩ := w
  have k := ha _ hw
  simp only [Row.fits, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : reg = r := Nat.eq_of_beq_eq_true h1
  subst h1
  refine k fun a e => ?_
  simp only at e
  subst e
  cases g with
  | none => simp at h2
  | some c =>
    have h2 : a = c := Nat.eq_of_beq_eq_true h2
    exact h2 ▸ hg c rfl
theorem cst_enc {w : ℕ} {k : ℤ} (h : ((w % P192 : ℕ) : ℤ) = P50 + k * P24 ∧ ((w / P192 : ℕ) : ℤ) = P50 - k * P24 ∧ k * P24 ≤ P48 ∧ -P48 ≤ k * P24) :
    Enc w (k : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : (((w % P192 : ℕ) : ℤ) : ℝ) = ((P50 + k * P24 : ℤ) : ℝ) := by rw [h1]
  have a2 : (((w / P192 : ℕ) : ℤ) : ℝ) = ((P50 - k * P24 : ℤ) : ℝ) := by rw [h2]
  rw [Int.cast_natCast] at a1 a2
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [a1]; push_cast; linarith
  · rw [a2]; push_cast; linarith
set_option linter.unusedTactic false in
theorem fits_valid {S : Sys} {v : ℕ → ℝ} (hv : S.Holds v) {av : List Row} (ha : ∀ w ∈ av, w.Holds v) :
    ∀ (l : List Op) (ix ms : List ℕ) (gs : List Gate) (i : ℕ), gs = S.gates.drop i → fits av l ix ms gs (S.nv + i) = true → Valid l (ms.map v) := by
  intro l
  induction l with
  | nil => intros; exact .nil
  | cons o l ih =>
    intro ix ms gs i hi h
    cases o with
    | row x =>
      simp only [fits] at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact .cons (.row (place_at h1) (row_of_any ha h2 (by simp))) (ih _ _ _ _ hi h3)
      · simp at h
    | grow x g =>
      simp only [fits] at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        exact .cons (.grow (place_at h1) (place_at h2) fun hc => row_of_any ha h3 (by rintro c ⟨⟩; exact hc)) (ih _ _ _ _ hi h4)
      · simp at h
    | _ =>
      cases ix with
      | nil => simp [fits] at h
      | cons k ix =>
        simp only [fits] at h
        split at h
        · rename_i g gs' e
          simp only [Bool.and_eq_true] at h
          obtain ⟨h2, h3⟩ := h
          subst hi
          rw [List.drop_drop] at e
          have e1 : S.gates[i + k]? = some g := by
            have := congrArg (·[0]?) e; simpa using this
          have e2 : gs' = S.gates.drop (i + k + 1) := by
            have := congrArg (·.drop 1) e; simpa [List.drop_drop] using this.symm
          have hg : v (S.nv + i + k) = g.val v := by rw [Nat.add_assoc]; exact hv.gates _ _ e1
          have t := ih _ _ _ (i + k + 1) e2 (by rwa [show S.nv + (i + k + 1) = S.nv + i + k + 1 by omega])
          split at h3 <;> first
            | (rename_i q1 q2; exfalso; revert q1; simp; done)
            | (rename_i q1; cases q1; simp only [Bool.and_eq_true] at h3
               exact .cons (by first
                | exact .add (place_at h3.1) (place_at h3.2) hg
                | exact .sub (place_at h3.1) (place_at h3.2) hg
                | exact .mul (place_at h3.1) (place_at h3.2) hg
                | exact .div (place_at h3.1) (place_at h3.2) hg
                | exact .min (place_at h3.1) (place_at h3.2) hg) t)
            | (rename_i q1; cases q1; exact .cons (.cst (by rw [hg]; exact cst_enc (of_decide_eq_true h3))) t)
            | (exfalso; simp at h3; done)
            | (rename_i q1; exfalso; revert q1; simp; done)
        · simp at h
theorem Prog.valid {S : Sys} (p : Prog S) {v : ℕ → ℝ} (hv : S.Holds v) (hs : S.State v p.need) :
    Valid p.ops ((List.range S.nv).map v) ∧ p.ops.length ≤ P14 := by
  have h := p.ok
  rw [Bool.and_eq_true] at h
  exact ⟨fits_valid hv (avail_holds hv hs) _ _ _ _ 0 rfl h.1, Nat.le_of_ble_eq_true h.2⟩

/-! ### The checker is sound -/

theorem find_sound {S : Sys} (T : Tab S) (P : Prop) : ∀ (c : ℕ) (k : Prog S → Bool), T.find c k = true → (∀ p, k p = true → P) → P := by
  induction T with
  | nil => intro c k h _; exact absurd h (by simp [Tab.find])
  | leaf p => intro c k h hk; exact hk p h
  | node l r hl hr =>
    intro c k h hk
    have e : (Tab.node l r).find c k = if c % 2 = 0 then l.find (c / 2) k else r.find (c / 2) k := by
      show (Bool.rec (motive := fun _ => Bool) (r.find (Nat.div c 2) k) (l.find (Nat.div c 2) k) (Nat.beq (Nat.mod c 2) 0) : Bool) = _
      simp only [recBool, nbeq, nmod, ndiv]
    rw [e] at h
    split_ifs at h
    · exact hl _ _ h hk
    · exact hr _ _ h hk
/-- All boxes of the stack are closed. -/
def Sys.All (S : Sys) : Stk → Prop
  | .nil => True
  | .cons X s t => S.Closed X s ∧ S.All t
theorem push_sound {S : Sys} {X s : ℕ} {t : Stk} : ∀ l : List ℕ, S.All (push X s l t) →
    S.All t ∧ ∀ v, S.Holds v → EncL X ((List.range S.nv).map v) → S.State v s → ¬ ∃ i ∈ l, ∀ w ∈ S.alts.getD i [], w.Holds v := by
  intro l
  induction l with
  | nil => intro h; exact ⟨h, by simp⟩
  | cons i l ih =>
    intro h
    have h : S.Closed X (Nat.lor s (Nat.pow 2 i)) ∧ S.All (push X s l t) := h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h2
    refine ⟨h3, fun v hv hX hs hc => ?_⟩
    obtain ⟨k, hk, hw⟩ := hc
    rcases List.mem_cons.1 hk with rfl | hk
    · refine h1 v hv hX fun j hj => ?_
      have hj : (s ||| 2 ^ k).testBit j = true := hj
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hs j hj
      · rw [Nat.testBit_two_pow] at hj
        have : k = j := by simpa using hj
        exact this ▸ hw
    · exact h4 v hv hX hs ⟨k, hk, hw⟩
theorem known_sound {X s : ℕ} : ∀ l : List (ℕ × ℕ), known X s l = true → (X, s) ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [known])
  | cons g l ih =>
    intro h
    have e : known X s (g :: l) = if X = g.1 then if s = g.2 then true else known X s l else known X s l := by
      show (Bool.rec (motive := fun _ => Bool) (known X s l) (Bool.rec (motive := fun _ => Bool) (known X s l) true (Nat.beq s g.2))
          (Nat.beq X g.1) : Bool) = _
      simp only [recBool, nbeq]
    rw [e] at h
    split_ifs at h with h1 h2
    · rw [h1, h2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)
theorem nth_sound {k : List ℕ → Bool} : ∀ (l : List (List ℕ)) (i : ℕ), nth k l i = true → ∃ c ∈ l, k c = true := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (by simp [nth])
  | cons c l ih =>
    intro i h
    cases i with
    | zero => exact ⟨c, by simp, h⟩
    | succ i => obtain ⟨d, h1, h2⟩ := ih i h; exact ⟨d, by simp [h1], h2⟩
theorem step_sound {S : Sys} {X s D : ℕ} {t : Stk} {ih : ℕ → Stk → Bool} (hi : ∀ D t, ih D t = true → S.All t) (p : Prog S)
    (h : step S.nv X s D t ih p.need p.bits p.ops = true) : S.All (.cons X s t) := by
  have e : step S.nv X s D t ih p.need p.bits p.ops = if s &&& p.need = p.need then
      if GOAL ≤ top S.nv (run p.ops X D).W X (run p.ops X D).b then
        ih (Nat.shiftRight D p.bits) (.cons (cutBox (top S.nv (run p.ops X D).W X (run p.ops X D).b - GOAL) S.nv (run p.ops X D).W X) s t)
      else ih (Nat.shiftRight D p.bits) t else false := by
    unfold step finish; simp only [recBool, nbeq, nble, nsub]; rfl
  rw [e] at h
  split_ifs at h with h1 h2
  all_goals
    have key : ∀ v, S.Holds v → EncL X ((List.range S.nv).map v) → S.State v s → ∃ g : ℝ, 0 ≤ g ∧ (GOAL : ℝ) + g ≤ top S.nv (run p.ops X D).W X
        (run p.ops X D).b ∧
        ∀ V : ℕ, g ≤ V → EncL (cutBox V S.nv (run p.ops X D).W X) ((List.range S.nv).map v) := by
      intro v hv hX hs
      obtain ⟨k1, k2⟩ := p.valid hv fun i hi => hs i (by
        have : (s &&& p.need).testBit i = true := by rw [h1]; exact hi
        rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1)
      obtain ⟨c, c1, c2⟩ := (run_sound k1 k2 X D hX).out
      have hn : ((p.ops.length : ℕ) : ℝ) ≤ P14 := by exact_mod_cast k2
      obtain ⟨g, g0, g1, g2⟩ := top_sound (by omega) _ _ _ (run p.ops X D).b _ c1 hX
      rw [List.length_map, List.length_range] at g1 g2
      exact ⟨g, g0, by linarith, g2⟩
  · obtain ⟨k1, k2⟩ := hi _ _ h
    refine ⟨fun v hv hX hs => ?_, k2⟩
    obtain ⟨g, g0, g1, g2⟩ := key v hv hX hs
    exact k1 v hv (g2 _ (by rw [Nat.cast_sub h2]; push_cast; linarith)) hs
  · refine ⟨fun v hv hX hs => ?_, hi _ _ h⟩
    obtain ⟨g, g0, g1, g2⟩ := key v hv hX hs
    refine h2 ?_
    have : (GOAL : ℝ) ≤ top S.nv (run p.ops X D).W X (run p.ops X D).b := by linarith
    exact_mod_cast this
theorem act_sound {S : Sys} {T : Tab S} {G : List (ℕ × ℕ)} (hG : ∀ g ∈ G, S.Closed g.1 g.2) {ih : ℕ → Stk → Bool}
    (hi : ∀ D t, ih D t = true → S.All t) {X s : ℕ} {t : Stk} {D c : ℕ} (h : act S T G ih X s t D c = true) : S.All (.cons X s t) := by
  unfold act at h
  simp only [recBool, nble, nbeq, nsub] at h
  split_ifs at h with h1 h2 h3 h4
  · exact find_sound T _ _ _ h fun p hp => step_sound hi p hp
  · exact ⟨hG _ (known_sound _ h4), hi _ _ h⟩
  · obtain ⟨l, hl, h⟩ := nth_sound _ _ h
    obtain ⟨k1, k2⟩ := push_sound _ (hi _ _ h)
    exact ⟨fun v hv hX hs => k2 v hv hX hs (hv.clauses _ hl), k1⟩
  · obtain ⟨k1, k2, k3⟩ := hi _ _ h
    refine ⟨fun v hv hX hs => ?_, k3⟩
    rcases half_sound c X hX with h | h
    · exact k1 v hv h hs
    · exact k2 v hv h hs
/-- **Soundness.** If the checker accepts, no box of the stack contains a solution. -/
theorem check_sound (S : Sys) (T : Tab S) (G : List (ℕ × ℕ)) (hG : ∀ g ∈ G, S.Closed g.1 g.2) (n : ℕ) :
    ∀ D t, check S T G n D t = true → S.All t := by
  induction n with
  | zero => intro D t h; exact absurd h (by simp [check])
  | succ n ih =>
    intro D t h
    cases t with
    | nil => trivial
    | cons X s t => exact act_sound (ih := check S T G n) hG ih h

/-! ### Boxes with integer ends -/

/-- The number of a box; the ends are in units `2⁻²⁴`. -/
def boxNumber : List (ℤ × ℤ) → ℕ
  | [] => 0
  | b :: B => (P50 + b.2).toNat + (P50 - b.1).toNat * P192 + boxNumber B * P384
/-- The numbers `xs` lie between the ends. -/
def InBox : List (ℤ × ℤ) → List ℝ → Prop
  | b :: B, x :: xs => ((b.1 : ℝ) ≤ x * P24 ∧ x * P24 ≤ b.2) ∧ InBox B xs
  | [], [] => True
  | _, _ => False
theorem boxNumber_enc : ∀ (B : List (ℤ × ℤ)) (xs : List ℝ), (∀ b ∈ B, -P48 ≤ b.1 ∧ b.2 ≤ P48) → InBox B xs → EncL (boxNumber B) xs := by
  intro B
  induction B with
  | nil => intro xs _ h; cases xs with
    | nil => trivial
    | cons x xs => exact h.elim
  | cons b B ih =>
    intro xs hr h
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      obtain ⟨⟨z1, z2⟩, h⟩ := h
      obtain ⟨r1, r2⟩ := hr b (by simp)
      have r3 : b.1 ≤ b.2 := by
        have : (b.1 : ℝ) ≤ b.2 := z1.trans z2
        exact_mod_cast this
      refine (ih xs (fun b hb => hr b (by simp [hb])) h).cons (z := (P50 + b.2).toNat + (P50 - b.1).toNat * P192) ?_
      have q1 : (((P50 + b.2).toNat : ℕ) : ℤ) = P50 + b.2 := Int.toNat_of_nonneg (by omega)
      have q2 : (((P50 - b.1).toNat : ℕ) : ℤ) = P50 - b.1 := Int.toNat_of_nonneg (by omega)
      generalize (P50 + b.2).toNat = v at *
      generalize (P50 - b.1).toNat = u at *
      unfold Enc
      rw [modM v u (by omega), divM v u (by omega)]
      have q1' : (v : ℝ) = P50 + b.2 := by exact_mod_cast q1
      have q2' : (u : ℝ) = P50 - b.1 := by exact_mod_cast q2
      exact ⟨by omega, by omega, by rw [q1']; linarith, by rw [q2']; linarith⟩
/-- How a certificate `D` with less than `n` codes is used. -/
theorem Sys.closed {S : Sys} (T : Tab S) (G : List (ℕ × ℕ)) (hG : ∀ g ∈ G, S.Closed g.1 g.2) (n D X s : ℕ)
    (h : check S T G n D (.cons X s .nil) = true) : S.Closed X s := (check_sound S T G hG n D _ h).1


/-! ### From real numbers to registers -/

/-- The value of every register, if `v` gives the letters; `i` is the number of the first gate. -/
noncomputable def values : List Gate → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, v => v
  | g :: gs, i, v => values gs (i + 1) fun j => if j = i then g.val v else v j
def Gate.before (i : ℕ) : Gate → Bool
  | .const _ => true
  | .add x y | .sub x y | .mul x y | .div x y | .min x y => Nat.blt x i && Nat.blt y i
/-- The arguments of every gate are earlier registers. -/
def ordered : List Gate → ℕ → Bool
  | [], _ => true
  | g :: gs, i => g.before i && ordered gs (i + 1)
theorem values_of_lt : ∀ (gs : List Gate) (i : ℕ) (v : ℕ → ℝ) (j : ℕ), j < i → values gs i v j = v j := by
  intro gs
  induction gs with
  | nil => intros; rfl
  | cons g gs ih =>
    intro i v j h
    have := ih (i + 1) (fun j => if j = i then g.val v else v j) j (by omega)
    rw [values, this, ite_eq_right (by omega)]
theorem Gate.val_congr {v w : ℕ → ℝ} {g : Gate} {i : ℕ} (h : g.before i = true) (e : ∀ j < i, v j = w j) : g.val v = g.val w := by
  cases g with
  | const k => rfl
  | _ =>
    simp only [Gate.before, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [Gate.val, e _ h.1, e _ h.2]
theorem values_gate : ∀ (gs : List Gate) (i : ℕ) (v : ℕ → ℝ), ordered gs i = true → ∀ k g, gs[k]? = some g → values gs i v (i + k) = g.val
    (values gs i v) := by
  intro gs
  induction gs with
  | nil => intro i v _ k g h; simp at h
  | cons g gs ih =>
    intro i v ho k g' h
    rw [ordered, Bool.and_eq_true] at ho
    cases k with
    | zero =>
      simp at h; subst h
      rw [Gate.val_congr (w := v) ho.1 fun j hj => values_of_lt (g :: gs) i v j hj]
      have := values_of_lt gs (i + 1) (fun j => if j = i then g.val v else v j) i (Nat.lt_succ_self i)
      simpa [values] using this
    | succ k =>
      have := ih (i + 1) (fun j => if j = i then g.val v else v j) ho.2 k g' (by simpa using h)
      rw [values, show i + (k + 1) = i + 1 + k by omega]; exact this
/-- The registers of the system `S`, computed from the letters `xs`. -/
noncomputable def Sys.value (S : Sys) (xs : List ℝ) : ℕ → ℝ := values S.gates S.nv fun i => xs.getD i 0
/-- **The result for real numbers.** The letters `xs` lie in a closed box `B`. Then not all rows and clauses hold. -/
theorem Sys.Closed.absurd {S : Sys} {B : List (ℤ × ℤ)} {X : ℕ} (h : S.Closed X 0) (ho : ordered S.gates S.nv = true) (hX : boxNumber B = X)
    (hr : (B.all fun b => decide (-P48 ≤ b.1 ∧ b.2 ≤ P48)) = true) {xs : List ℝ} (hl : xs.length = S.nv) (hB : InBox B xs)
    (rows : ∀ w ∈ S.rows, w.Holds (S.value xs)) (clauses : ∀ c ∈ S.clauses, ∃ i ∈ c, ∀ w ∈ S.alts.getD i [], w.Holds (S.value xs)) : False := by
  have e : (List.range S.nv).map (S.value xs) = xs := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, Sys.value, values_of_lt _ _ _ _ (by omega)]
    simp [h2]
  refine h (S.value xs) ⟨fun i g hg => values_gate _ _ _ ho i g hg, rows, clauses⟩ ?_ fun i hi => by simp at hi
  rw [e, ← hX]
  exact boxNumber_enc B xs (fun b hb => of_decide_eq_true (List.all_eq_true.1 hr b hb)) hB
/-- To glue two boxes: letter `j` below or above a cut. -/
theorem Sys.Closed.glue {S : Sys} {X s : ℕ} (j : ℕ) (h1 : S.Closed (half false j X) s) (h2 : S.Closed (half true j X) s) : S.Closed X s :=
  fun v hv hX hs => (half_sound j X hX).elim (fun h => h1 v hv h hs) fun h => h2 v hv h hs

end MinimalityLibrary.EmptyBoxCertificate
