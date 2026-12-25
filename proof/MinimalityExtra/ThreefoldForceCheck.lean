module

public import MinimalityExtra.KroneckerSign
public import MinimalityExtra.ThreefoldLoads
import Mathlib.Tactic

/-!
# Forces for the views of a solid with a three-fold axis: the check

The views are cut into triangles. On each triangle (`Cell`) the forces come from tetrahedra of vertices with a symmetric matrix for each, linear in the view, and either
constant or linear in the parameters.
The balance is an identity. That a force is strictly inward says that certain polynomials are positive, in the coordinates of the view and in those of the
parameters. `Cell.ok` computes each polynomial as one integer, its value at powers of a large number, and reads the signs of all coefficients from the bits of this
integer (`MinimalityExtra.KroneckerSign`).

* `Cell.loaded`: if a triangle passes the test, there are forces in balance (`Loaded`) at each view on its faces, for all parameters in the interior of a
  tetrahedron (`Simplex.In`).
-/

@[expose] public section

namespace ThreefoldRigid

open KroneckerSign

/-! ### Computed values -/

/-- Compute the number, then go on with `k`. -/
def fn {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Compute the number, then go on with `k`. -/
def fz {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => fn n fun n => k (.ofNat n)
  | .negSucc n => fn n fun n => k (.negSucc n)

/-- A polynomial with integer coefficients as the kernel sees it: its value `z` at powers of a large number, and a bound `n` for the sum of the absolute
values of its coefficients. -/
structure Kr where
  z : ℤ
  n : ℕ

namespace Kr
instance : Zero Kr := ⟨⟨0, 0⟩⟩
instance : Add Kr := ⟨fun a b => ⟨a.z + b.z, a.n + b.n⟩⟩
instance : Sub Kr := ⟨fun a b => ⟨a.z - b.z, a.n + b.n⟩⟩
instance : Mul Kr := ⟨fun a b => ⟨a.z * b.z, a.n * b.n⟩⟩

/-- Compute the value and the bound, then go on with `f`. -/
def fc {α : Type} (k : Kr) (f : Kr → α) : α := fz k.z fun z => fn k.n fun n => f ⟨z, n⟩
end Kr
/-! ### The construction of the forces, over any ring -/

/-- A vector. -/
structure V3 (α : Type) where
  x : α
  y : α
  z : α

/-- The data of a calculation: the parameters `W = 1`, `X`, `Z`, `G`, the linear forms in the coordinates of a view in its triangle, and
the factors of the matrices: the barycentric coordinates of the parameters, and their sum. -/
structure Env (α : Type) where
  W : α
  X : α
  Z : α
  G : α
  lin : ℤ → ℤ → ℤ → α
  fac : Fin 5 → α

/-- The corners of the triangles; `o` is the vector `0`. -/
inductive Cor where
  | O | A | K | N | Q | R | W | Z | H | U | C | B | M | P | o

/-- A symmetric matrix of integers: the diagonal, and then the entries `xy`, `xz`, `yz`. -/
structure Mat where
  xx : ℤ
  yy : ℤ
  zz : ℤ
  xy : ℤ
  xz : ℤ
  yz : ℤ

/-- Four vertices, and a matrix at each corner of the triangle of views. The matrices are multiplied with the factor `k` (`Env.fac`). -/
structure Tet where
  k : Fin 5
  a : Fin 7
  b : Fin 7
  c : Fin 7
  d : Fin 7
  m0 : Mat
  m1 : Mat
  m2 : Mat

/-- A vertex `v` of a tetrahedron; `p`, `q`, `r` are the others, in the order that gives the inner normal of their face. -/
structure Slot where
  k : Fin 5
  v : Fin 7
  p : Fin 7
  q : Fin 7
  r : Fin 7
  m0 : Mat
  m1 : Mat
  m2 : Mat

/-- The four vertices of each tetrahedron. -/
def slots : List Tet → List Slot
  | [] => []
  | ⟨k, a, b, c, d, m0, m1, m2⟩ :: L =>
    ⟨k, a, b, d, c, m0, m1, m2⟩ :: ⟨k, b, a, c, d, m0, m1, m2⟩ :: ⟨k, c, a, d, b, m0, m1, m2⟩ :: ⟨k, d, a, b, c, m0, m1, m2⟩ :: slots L

section
variable {α : Type} [Zero α] [Add α] [Sub α] [Mul α]

namespace V3
def add (v w : V3 α) : V3 α := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩
def sub (v w : V3 α) : V3 α := ⟨v.x - w.x, v.y - w.y, v.z - w.z⟩
def smul (a : α) (v : V3 α) : V3 α := ⟨a * v.x, a * v.y, a * v.z⟩
def dot (v w : V3 α) : α := v.x * w.x + v.y * w.y + v.z * w.z
def cross (v w : V3 α) : V3 α := ⟨v.y * w.z - v.z * w.y, v.z * w.x - v.x * w.z, v.x * w.y - v.y * w.x⟩
end V3

/-- The vertices. -/
def Env.vtx (E : Env α) : Fin 7 → V3 α
  | 0 => ⟨E.W, 0, 0⟩
  | 1 => ⟨0, E.W, 0⟩
  | 2 => ⟨0, 0, E.W⟩
  | 3 => ⟨E.Z, E.X, E.X⟩
  | 4 => ⟨E.X, E.Z, E.X⟩
  | 5 => ⟨E.X, E.X, E.Z⟩
  | 6 => ⟨0, 0, 0⟩

/-- The corners. -/
def Env.cor (E : Env α) : Cor → V3 α
  | .O => ⟨E.W, E.W, E.W⟩
  | .A => ⟨E.W, 0, 0⟩
  | .K => ⟨E.W, E.W, 0⟩
  | .N => ⟨E.W, 0, 0 - E.W⟩
  | .Q => ⟨E.W + E.W, 0 - E.W, 0 - E.W⟩
  | .R => ⟨E.W, E.W, 0 - (E.W + E.W)⟩
  | .W => ⟨((E.W + E.W) + (E.W + E.W + E.W + E.W)) + (E.W + E.W + E.W + E.W) + (E.W + E.W + E.W + E.W), (E.W + E.W + E.W + E.W) + (E.W + E.W + E.W + E.W) + E.W, 0⟩
  | .Z => ⟨E.X + E.X - E.W, E.Z, 0⟩
  | .H => ⟨E.X + E.X - E.W - E.Z, E.Z, E.Z⟩
  | .U => ⟨E.X + E.X - E.W, E.X + E.X - E.W, E.Z + E.Z⟩
  | .C => ⟨E.X, E.Z, E.X - E.W⟩
  | .B => ⟨E.X + E.Z, 0, E.X - E.W⟩
  | .M => ⟨E.X + E.Z, E.X + E.Z, (E.X - E.W) + (E.X - E.W)⟩
  | .P => ⟨E.W + E.Z, E.X - E.W, E.X - E.W⟩
  | .o => ⟨0, 0, 0⟩

/-- The matrix `(1 - g) 1 + g J` of the products of the edges at the apex. -/
def Env.gram (E : Env α) (v : V3 α) : V3 α :=
  (V3.smul (E.W - E.G) v).add (V3.smul E.G ⟨v.x + v.y + v.z, v.x + v.y + v.z, v.x + v.y + v.z⟩)
/-- The matrix `(1 + 2 g) 1 - g J`, a multiple of its inverse. -/
def Env.cogr (E : Env α) (v : V3 α) : V3 α :=
  (V3.smul (E.W + (E.G + E.G)) v).sub (V3.smul E.G ⟨v.x + v.y + v.z, v.x + v.y + v.z, v.x + v.y + v.z⟩)

/-- The view. -/
def Env.view (E : Env α) (c0 c1 c2 : Cor) : V3 α :=
  ((V3.smul (E.lin 1 0 0) (E.cor c0)).add (V3.smul (E.lin 0 1 0) (E.cor c1))).add (V3.smul (E.lin 0 0 1) (E.cor c2))

/-- The gradient of the barycentric coordinate of the vertex `t.v`, times a common factor. -/
def Env.grad (E : Env α) (t : Slot) : V3 α := ((E.vtx t.q).sub (E.vtx t.p)).cross ((E.vtx t.r).sub (E.vtx t.p))

/-- The matrix at a view, applied to a vector. -/
def Env.app (E : Env α) (t : Slot) (v : V3 α) : V3 α :=
  V3.smul (E.fac t.k) ⟨E.lin t.m0.xx t.m1.xx t.m2.xx * v.x + E.lin t.m0.xy t.m1.xy t.m2.xy * v.y + E.lin t.m0.xz t.m1.xz t.m2.xz * v.z,
    E.lin t.m0.xy t.m1.xy t.m2.xy * v.x + E.lin t.m0.yy t.m1.yy t.m2.yy * v.y + E.lin t.m0.yz t.m1.yz t.m2.yz * v.z,
    E.lin t.m0.xz t.m1.xz t.m2.xz * v.x + E.lin t.m0.yz t.m1.yz t.m2.yz * v.y + E.lin t.m0.zz t.m1.zz t.m2.zz * v.z⟩

/-- The part of a tetrahedron in the force at one of its vertices: the force is `part × u`. There are two kinds of forces, both linear in the matrix. -/
def Env.part (E : Env α) (form : Bool) (u : V3 α) (t : Slot) : V3 α :=
  cond form (E.cogr (E.app t ((E.gram u).cross (E.grad t)))) (E.app t (u.cross (E.cogr (E.grad t))))

/-- The sum of the parts at the vertex `i`, added to `s`. -/
def Env.parts (E : Env α) (form : Bool) (u : V3 α) (i : Fin 7) : List Slot → V3 α → V3 α
  | [], s => s
  | t :: L, s => cond (t.v == i) (E.parts form u i L (s.add (E.part form u t))) (E.parts form u i L s)

/-- The force at the vertex `i`. -/
def Env.force (E : Env α) (form : Bool) (u : V3 α) (i : Fin 7) (L : List Slot) : V3 α := (E.parts form u i L ⟨0, 0, 0⟩).cross u
end
/-! ### The check -/

/-- A triangle of views with its forces. The forces are at the vertices in `I`. The faces are those parts of the triangle where all of them are strict. The
calculation is in the base `2 ^ b`. -/
structure Cell where
  form : Bool
  b : ℕ
  c0 : Cor
  c1 : Cor
  c2 : Cor
  I : List (Fin 7)
  tets : List Tet
  faces : List (Bool × Bool × Bool)

/-- Compute the vector, then go on with `k`. -/
def V3.fc {α : Type} (v : V3 Kr) (k : V3 Kr → α) : α := v.x.fc fun x => v.y.fc fun y => v.z.fc fun z => k ⟨x, y, z⟩

/-- Four integers: a linear form in the barycentric coordinates of a tetrahedron. -/
structure L4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- A tetrahedron of parameters `x`, `z`, `g`: its corners are the columns of `X`, `Z`, `G`, divided by `Q`. -/
structure Simplex where
  Q : ℤ
  X : L4
  Z : L4
  G : L4

/-- The factors of the matrices: the four coordinates and their sum. -/
def unit : Fin 5 → L4
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨1, 1, 1, 1⟩

/-- A linear form in the coordinates of the parameters, for the calculation. -/
def L4.K (b : ℕ) (l : L4) : Kr :=
  ⟨l.a + l.b * 2 ^ b + l.c * 2 ^ (9 * b) + l.d * 2 ^ (73 * b), l.a.natAbs + l.b.natAbs + l.c.natAbs + l.d.natAbs⟩

/-- The parameters, times `Q`, as linear forms in the coordinates of the tetrahedron, and the linear forms in the coordinates of the view. -/
def envK (T : Simplex) (b : ℕ) : Env Kr where
  W := L4.K b ⟨T.Q, T.Q, T.Q, T.Q⟩
  X := T.X.K b
  Z := T.Z.K b
  G := T.G.K b
  lin c d e := ⟨c + d * 2 ^ (640 * b) + e * 2 ^ (2560 * b), c.natAbs + d.natAbs + e.natAbs⟩
  fac k := (unit k).K b

/-- `Env.part`, computed step by step. -/
def partK {α : Type} (E : Env Kr) (form : Bool) (u gu : V3 Kr) (t : Slot) (k : V3 Kr → α) : α :=
  (E.grad t).fc fun h => cond form
    ((gu.cross h).fc fun a => (E.app t a).fc fun a => (E.cogr a).fc k)
    ((E.cogr h).fc fun a => (u.cross a).fc fun a => (E.app t a).fc k)

/-- `Env.parts`, computed step by step. -/
def partsK {α : Type} (E : Env Kr) (form : Bool) (u gu : V3 Kr) (i : Fin 7) (k : V3 Kr → α) : List Slot → V3 Kr → α
  | [], s => k s
  | t :: L, s => cond (t.v == i) (partK E form u gu t fun a => (s.add a).fc fun s => partsK E form u gu i k L s) (partsK E form u gu i k L s)

/-- The digits that belong to the monomials in the coordinates of the view that do not vanish on a face, in blocks of `640`. -/
def monos : Bool × Bool × Bool → List ℕ
  | (a, b, c) => (cond (a && b && c) [5] []) ++ (cond (a && b) [1, 2] []) ++ (cond (a && c) [4, 8] []) ++ (cond (b && c) [6, 9] []) ++
      (cond a [0] []) ++ (cond b [3] []) ++ (cond c [12] [])

/-- The test for a polynomial, given by its value `r.z`: no digit has its highest bit, and on each face one of the blocks does not vanish. -/
def rowOK (b M P : ℕ) (faces : List (Bool × Bool × Bool)) (r : Kr) : Bool :=
  decide (r.n < 2 ^ (b - 1)) && decide (0 ≤ r.z) && decide (r.z.toNat < 2 ^ (b * 8320)) && decide (Nat.land r.z.toNat M = 0) &&
    faces.all fun F => (monos F).any fun m => !decide (Nat.shiftRight r.z.toNat (b * (640 * m)) % P = 0)

/-- The test for a force. -/
def forceOK (C : Cell) (E : Env Kr) (M P : ℕ) (i : Fin 7) (f : V3 Kr) : Bool :=
  cond (C.I.contains i)
    ([0, 1, 2, 3, 4, 5, 6].all fun j => (i == j) || (f.dot ((E.vtx i).sub (E.vtx j))).fc fun r => rowOK C.b M P C.faces r)
    (decide (f.x.z = 0 ∧ f.y.z = 0 ∧ f.z.z = 0 ∧ f.x.n < 2 ^ (C.b - 1) ∧ f.y.n < 2 ^ (C.b - 1) ∧ f.z.n < 2 ^ (C.b - 1)))

/-- The test for all forces at the vertex `i`. -/
def Cell.check (T : Simplex) (C : Cell) (i : Fin 7) : Bool :=
  fn (2 ^ (C.b - 1) * ((2 ^ (C.b * 8320) - 1) / (2 ^ C.b - 1))) fun M => fn (2 ^ (C.b * 640)) fun P =>
  let E := envK T C.b
  (E.view C.c0 C.c1 C.c2).fc fun u => (E.gram u).fc fun gu =>
    partsK E C.form u gu i (fun s => (s.cross u).fc fun f => forceOK C E M P i f) (slots C.tets) ⟨0, 0, 0⟩
/-! ### Soundness: step by step is the same -/

theorem fn_eq {α : Type} (n : ℕ) (k : ℕ → α) : fn n k = k n := by cases n <;> rfl
theorem fz_eq {α : Type} (x : ℤ) (k : ℤ → α) : fz x k = k x := by cases x <;> simp only [fz, fn_eq]
theorem Kr.fc_eq {α : Type} (r : Kr) (k : Kr → α) : r.fc k = k r := by simp only [Kr.fc, fn_eq, fz_eq]
theorem V3.fc_eq {α : Type} (v : V3 Kr) (k : V3 Kr → α) : v.fc k = k v := by simp only [V3.fc, Kr.fc_eq]

theorem partK_eq {α : Type} (E : Env Kr) (form : Bool) (u : V3 Kr) (t : Slot) (k : V3 Kr → α) :
    partK E form u (E.gram u) t k = k (E.part form u t) := by
  cases form <;> simp only [partK, Env.part, V3.fc_eq, Bool.cond_true, Bool.cond_false]

theorem partsK_eq {α : Type} (E : Env Kr) (form : Bool) (u : V3 Kr) (i : Fin 7) (k : V3 Kr → α) (L : List Slot) (s : V3 Kr) :
    partsK E form u (E.gram u) i k L s = k (E.parts form u i L s) := by
  induction L generalizing s with
  | nil => rfl
  | cons t L ih => simp only [partsK, Env.parts, partK_eq, V3.fc_eq, ih]; cases (t.v == i) <;> rfl

/-! ### Soundness: polynomials -/

/-- The grading: the coordinates `0, 1, 2` of the view, and the coordinates `3, 4, 5, 6` of the parameters. -/
def wt : Fin 7 → ℕ × ℕ := ![(1, 0), (1, 0), (1, 0), (0, 1), (0, 1), (0, 1), (0, 1)]
/-- The places of the variables. -/
def kk : Fin 7 → ℕ := ![0, 640, 2560, 0, 1, 9, 73]

theorem weight_wt (d : Fin 7 →₀ ℕ) : Finsupp.weight wt d = (d 0 + d 1 + d 2, d 3 + d 4 + d 5 + d 6) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_seven]
  simp [wt, add_assoc]

theorem sum_kk (d : Fin 7 →₀ ℕ) : ∑ i, d i * kk i = 640 * d 1 + 2560 * d 2 + d 4 + 9 * d 5 + 73 * d 6 := by
  rw [Fin.sum_univ_seven]; simp [kk]; ring

theorem separates {e : ℕ} (he : e ≤ 8) : Separates wt kk (3, e) := by
  intro d d' h h' hs
  rw [weight_wt, Prod.mk.injEq] at h h'
  rw [sum_kk, sum_kk] at hs
  have a1 : d 1 + 4 * d 2 = d' 1 + 4 * d' 2 := by omega
  have a2 : d 4 + 9 * d 5 + 73 * d 6 = d' 4 + 9 * d' 5 + 73 * d' 6 := by omega
  have a3 : d 6 = d' 6 := by omega
  have a4 : d 5 = d' 5 := by omega
  have a5 : d 2 = d' 2 := by omega
  ext i
  fin_cases i <;> simp <;> omega

/-- The real number `a` is represented by `k`. -/
def Rk (b : ℕ) (ρ : Fin 7 → ℝ) (m : ℕ × ℕ) (a : ℝ) (k : Kr) : Prop := Rep wt kk (2 ^ b) ρ m a k.z k.n

section
variable {b : ℕ} {ρ : Fin 7 → ℝ} {m m' : ℕ × ℕ}

theorem Rk.zero : Rk b ρ m 0 0 := Rep.zero m
theorem Rk.add {a a' : ℝ} {k k' : Kr} (h : Rk b ρ m a k) (h' : Rk b ρ m a' k') : Rk b ρ m (a + a') (k + k') := Rep.add h h'
theorem Rk.sub {a a' : ℝ} {k k' : Kr} (h : Rk b ρ m a k) (h' : Rk b ρ m a' k') : Rk b ρ m (a - a') (k - k') := Rep.sub h h'
theorem Rk.mul {a a' : ℝ} {k k' : Kr} (h : Rk b ρ m a k) (h' : Rk b ρ m' a' k') : Rk b ρ (m + m') (a * a') (k * k') := Rep.mul h h'

/-- The vector `v` is represented by `k`. -/
def Rv (b : ℕ) (ρ : Fin 7 → ℝ) (m : ℕ × ℕ) (v : V3 ℝ) (k : V3 Kr) : Prop := Rk b ρ m v.x k.x ∧ Rk b ρ m v.y k.y ∧ Rk b ρ m v.z k.z

theorem Rv.zero : Rv b ρ m ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ := ⟨Rk.zero, Rk.zero, Rk.zero⟩
variable {v w : V3 ℝ} {k l : V3 Kr}
theorem Rv.add (h : Rv b ρ m v k) (h' : Rv b ρ m w l) : Rv b ρ m (v.add w) (k.add l) := ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩
theorem Rv.sub (h : Rv b ρ m v k) (h' : Rv b ρ m w l) : Rv b ρ m (v.sub w) (k.sub l) := ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, h.2.2.sub h'.2.2⟩
theorem Rv.smul {a : ℝ} {r : Kr} (h : Rk b ρ m a r) (h' : Rv b ρ m' w l) : Rv b ρ (m + m') (V3.smul a w) (V3.smul r l) :=
  ⟨h.mul h'.1, h.mul h'.2.1, h.mul h'.2.2⟩
theorem Rv.dot (h : Rv b ρ m v k) (h' : Rv b ρ m' w l) : Rk b ρ (m + m') (v.dot w) (k.dot l) :=
  ((h.1.mul h'.1).add (h.2.1.mul h'.2.1)).add (h.2.2.mul h'.2.2)
theorem Rv.cross (h : Rv b ρ m v k) (h' : Rv b ρ m' w l) : Rv b ρ (m + m') (v.cross w) (k.cross l) :=
  ⟨(h.2.1.mul h'.2.2).sub (h.2.2.mul h'.2.1), (h.2.2.mul h'.1).sub (h.1.mul h'.2.2), (h.1.mul h'.2.1).sub (h.2.1.mul h'.1)⟩
theorem Rv.diag (h : Rv b ρ m v k) : Rv b ρ m ⟨v.x + v.y + v.z, v.x + v.y + v.z, v.x + v.y + v.z⟩ ⟨k.x + k.y + k.z, k.x + k.y + k.z, k.x + k.y + k.z⟩ :=
  have := (h.1.add h.2.1).add h.2.2; ⟨this, this, this⟩

/-- A linear form in the coordinates of the parameters. -/
def L4.R (ρ : Fin 7 → ℝ) (l : L4) : ℝ := l.a * ρ 3 + l.b * ρ 4 + l.c * ρ 5 + l.d * ρ 6

/-- The parameters and the linear forms, for real numbers. -/
def envR (T : Simplex) (ρ : Fin 7 → ℝ) : Env ℝ where
  W := L4.R ρ ⟨T.Q, T.Q, T.Q, T.Q⟩
  X := T.X.R ρ
  Z := T.Z.R ρ
  G := T.G.R ρ
  lin c d e := c * ρ 0 + d * ρ 1 + e * ρ 2
  fac k := (unit k).R ρ

/-- The calculation `F` represents the data `E`. -/
structure EnvRep (b : ℕ) (ρ : Fin 7 → ℝ) (E : Env ℝ) (F : Env Kr) : Prop where
  W : Rk b ρ (0, 1) E.W F.W
  X : Rk b ρ (0, 1) E.X F.X
  Z : Rk b ρ (0, 1) E.Z F.Z
  G : Rk b ρ (0, 1) E.G F.G
  lin : ∀ c d e, Rk b ρ (1, 0) (E.lin c d e) (F.lin c d e)
  fac : ∀ k, Rk b ρ (0, 1) (E.fac k) (F.fac k)

theorem rep4 (c d e f : ℤ) : Rep wt kk (2 ^ b) ρ (0, 1) (c * ρ 3 + d * ρ 4 + e * ρ 5 + f * ρ 6)
    (c + d * 2 ^ b + e * 2 ^ (9 * b) + f * 2 ^ (73 * b)) (c.natAbs + d.natAbs + e.natAbs + f.natAbs) := by
  have h := ((((Rep.var (wt := wt) (kk := kk) (B := 2 ^ b) (ρ := ρ) 3).smul c).add ((Rep.var 4).smul d)).add ((Rep.var 5).smul e)).add ((Rep.var 6).smul f)
  convert h using 1
  · rfl
  · simp [kk, ← pow_mul, mul_comm]
  · simp

theorem rep3 (c d e : ℤ) : Rep wt kk (2 ^ b) ρ (1, 0) (c * ρ 0 + d * ρ 1 + e * ρ 2)
    (c + d * 2 ^ (640 * b) + e * 2 ^ (2560 * b)) (c.natAbs + d.natAbs + e.natAbs) := by
  have h := (((Rep.var (wt := wt) (kk := kk) (B := 2 ^ b) (ρ := ρ) 0).smul c).add ((Rep.var 1).smul d)).add ((Rep.var 2).smul e)
  convert h using 1
  · rfl
  · simp [kk, ← pow_mul, mul_comm]
  · simp

theorem envRep (T : Simplex) (b : ℕ) (ρ : Fin 7 → ℝ) : EnvRep b ρ (envR T ρ) (envK T b) where
  W := rep4 _ _ _ _
  X := rep4 _ _ _ _
  Z := rep4 _ _ _ _
  G := rep4 _ _ _ _
  lin := rep3
  fac _ := rep4 _ _ _ _

variable {E : Env ℝ} {F : Env Kr}

theorem EnvRep.vtx (h : EnvRep b ρ E F) (i : Fin 7) : Rv b ρ (0, 1) (E.vtx i) (F.vtx i) := by
  fin_cases i
  exacts [⟨h.W, .zero, .zero⟩, ⟨.zero, h.W, .zero⟩, ⟨.zero, .zero, h.W⟩, ⟨h.Z, h.X, h.X⟩, ⟨h.X, h.Z, h.X⟩, ⟨h.X, h.X, h.Z⟩, .zero]

theorem EnvRep.cor (h : EnvRep b ρ E F) (c : Cor) : Rv b ρ (0, 1) (E.cor c) (F.cor c) := by
  cases c <;> refine ⟨?_, ?_, ?_⟩ <;>
    repeat first | exact h.W | exact h.X | exact h.Z | exact Rk.zero | refine Rk.add ?_ ?_ | refine Rk.sub ?_ ?_

theorem EnvRep.gram (h : EnvRep b ρ E F) (hv : Rv b ρ m v k) : Rv b ρ ((0, 1) + m) (E.gram v) (F.gram k) :=
  (Rv.smul (h.W.sub h.G) hv).add (Rv.smul h.G hv.diag)

theorem EnvRep.cogr (h : EnvRep b ρ E F) (hv : Rv b ρ m v k) : Rv b ρ ((0, 1) + m) (E.cogr v) (F.cogr k) :=
  (Rv.smul (h.W.add (h.G.add h.G)) hv).sub (Rv.smul h.G hv.diag)

theorem EnvRep.view (h : EnvRep b ρ E F) (c0 c1 c2 : Cor) : Rv b ρ (1, 1) (E.view c0 c1 c2) (F.view c0 c1 c2) :=
  ((Rv.smul (h.lin _ _ _) (h.cor c0)).add (Rv.smul (h.lin _ _ _) (h.cor c1))).add (Rv.smul (h.lin _ _ _) (h.cor c2))

theorem EnvRep.grad (h : EnvRep b ρ E F) (t : Slot) : Rv b ρ (0, 2) (E.grad t) (F.grad t) :=
  ((h.vtx _).sub (h.vtx _)).cross ((h.vtx _).sub (h.vtx _))

theorem EnvRep.app (h : EnvRep b ρ E F) (t : Slot) (hv : Rv b ρ m v k) : Rv b ρ ((0, 1) + ((1, 0) + m)) (E.app t v) (F.app t k) :=
  have H := fun c d e => h.lin c d e
  Rv.smul (h.fac t.k) ⟨(((H _ _ _).mul hv.1).add ((H _ _ _).mul hv.2.1)).add ((H _ _ _).mul hv.2.2), (((H _ _ _).mul hv.1).add ((H _ _ _).mul hv.2.1)).add ((H _ _ _).mul hv.2.2),
    (((H _ _ _).mul hv.1).add ((H _ _ _).mul hv.2.1)).add ((H _ _ _).mul hv.2.2)⟩

/-- The degree of the forces in the parameters. -/
def deg (form : Bool) : ℕ := cond form 6 5

theorem EnvRep.part (h : EnvRep b ρ E F) (form : Bool) (hv : Rv b ρ (1, 1) v k) (t : Slot) :
    Rv b ρ (2, deg form) (E.part form v t) (F.part form k t) := by
  cases form
  · exact h.app t (hv.cross (h.cogr (h.grad t)))
  · exact h.cogr (h.app t ((h.gram hv).cross (h.grad t)))

theorem EnvRep.parts (h : EnvRep b ρ E F) (form : Bool) (hv : Rv b ρ (1, 1) v k) (i : Fin 7) (L : List Slot) (hw : Rv b ρ (2, deg form) w l) :
    Rv b ρ (2, deg form) (E.parts form v i L w) (F.parts form k i L l) := by
  induction L generalizing w l with
  | nil => exact hw
  | cons t L ih =>
    simp only [Env.parts]
    cases (t.v == i)
    · exact ih hw
    · exact ih (hw.add (h.part form hv t))

theorem EnvRep.force (h : EnvRep b ρ E F) (form : Bool) (hv : Rv b ρ (1, 1) v k) (i : Fin 7) (L : List Slot) :
    Rv b ρ (3, deg form + 1) (E.force form v i L) (F.force form k i L) := (h.parts form hv i L .zero).cross hv

/-- On a face, the polynomials that pass the test are positive. -/
theorem pos_of_rowOK {e : ℕ} (he : e ≤ 8) {a : ℝ} {r : Kr} (h : Rk b ρ (3, e) a r) (hb : 0 < b) {faces : List (Bool × Bool × Bool)}
    (hr : rowOK b (2 ^ (b - 1) * ((2 ^ (b * 8320) - 1) / (2 ^ b - 1))) (2 ^ (b * 640)) faces r = true) {m0 m1 m2 : Bool} (hF : (m0, m1, m2) ∈ faces)
    (hρ : ∀ i, 0 ≤ ρ i) (h0 : m0 = true → 0 < ρ 0) (h1 : m1 = true → 0 < ρ 1) (h2 : m2 = true → 0 < ρ 2) (h3 : 0 < ρ 3) (h4 : 0 < ρ 4) (h5 : 0 < ρ 5)
    (h6 : 0 < ρ 6) : 0 < a := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := hr
  obtain ⟨m, hm, r6⟩ := r5 _ hF
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le r2
  rw [Rk, hN] at h
  rw [hN, Int.toNat_natCast] at r3 r4 r6
  obtain ⟨d, hd, d1, d2, d3⟩ := h.monomial_le hb (separates he) r1 (smallDigits_of_mask hb r3 r4) hρ (s := 640 * m) (l := 640)
    (by rwa [← Nat.shiftRight_eq_div_pow])
  refine lt_of_lt_of_le ?_ d3
  rw [weight_wt, Prod.mk.injEq] at hd
  rw [sum_kk] at d1 d2
  have hm' : d 1 + 4 * d 2 = m := by omega
  have key : (d 0 = 0 ∨ m0 = true) ∧ (d 1 = 0 ∨ m1 = true) ∧ (d 2 = 0 ∨ m2 = true) := by
    cases m0 <;> cases m1 <;> cases m2 <;> simp [monos] at hm ⊢ <;> omega
  have pw : ∀ i, (d i = 0 ∨ 0 < ρ i) → 0 < ρ i ^ d i := fun i hi => by
    rcases hi with hi | hi
    · rw [hi]; simp
    · exact pow_pos hi _
  refine Finset.prod_pos fun i _ => pw i ?_
  fin_cases i
  exacts [key.1.imp_right h0, key.2.1.imp_right h1, key.2.2.imp_right h2, .inr h3, .inr h4, .inr h5, .inr h6]
end

/-! ### The balance -/

/-- `Env.part` for any gradient. -/
def Env.partH (E : Env ℝ) (form : Bool) (u : V3 ℝ) (t : Slot) (h : V3 ℝ) : V3 ℝ :=
  cond form (E.cogr (E.app t ((E.gram u).cross h))) (E.app t (u.cross (E.cogr h)))

/-- The torque, up to a linear map, of the force from the gradient `h` at the point `v`. -/
def Env.tq (E : Env ℝ) (form : Bool) (u : V3 ℝ) (t : Slot) (v h : V3 ℝ) : V3 ℝ := v.cross (E.cogr ((E.partH form u t h).cross u))

/-- The unit vectors. -/
def e1 : V3 ℝ := ⟨1, 0, 0⟩
def e2 : V3 ℝ := ⟨0, 1, 0⟩
def e3 : V3 ℝ := ⟨0, 0, 1⟩

/-- A bilinear form. -/
def bil (f : V3 ℝ → V3 ℝ → ℝ) (v h : V3 ℝ) : ℝ :=
  v.x * h.x * f e1 e1 + v.x * h.y * f e1 e2 + v.x * h.z * f e1 e3 + v.y * h.x * f e2 e1 + v.y * h.y * f e2 e2 + v.y * h.z * f e2 e3 +
    v.z * h.x * f e3 e1 + v.z * h.y * f e3 e2 + v.z * h.z * f e3 e3

local macro "opn" : tactic => `(tactic| simp only [Env.tq, Env.partH, Env.app, Env.cogr, Env.gram, V3.cross, V3.add, V3.sub, V3.smul, e1, e2, e3, bil, Bool.cond_true, Bool.cond_false])

section
variable (E : Env ℝ) (form : Bool) (u : V3 ℝ) (t : Slot) (v h : V3 ℝ)

/-- A linear form. -/
def lnr (f : V3 ℝ → ℝ) (h : V3 ℝ) : ℝ := h.x * f e1 + h.y * f e2 + h.z * f e3

/-- The part is linear in the gradient. -/
theorem partH_eq : E.partH form u t h =
    ⟨lnr (fun h => (E.partH form u t h).x) h, lnr (fun h => (E.partH form u t h).y) h, lnr (fun h => (E.partH form u t h).z) h⟩ := by
  cases form <;> (simp only [lnr]; opn; congr 1 <;> ring)

local macro "lin1" : tactic => `(tactic| (
  simp only [Env.tq, bil, lnr]; rw [partH_eq E form u t h]; simp only [lnr]
  generalize E.partH form u t e1 = p, E.partH form u t e2 = q, E.partH form u t e3 = r
  simp only [Env.cogr, V3.cross, V3.add, V3.sub, V3.smul, e1, e2, e3]; ring))

theorem tq_x : (E.tq form u t v h).x = bil (fun v h => (E.tq form u t v h).x) v h := by lin1
theorem tq_y : (E.tq form u t v h).y = bil (fun v h => (E.tq form u t v h).y) v h := by lin1
theorem tq_z : (E.tq form u t v h).z = bil (fun v h => (E.tq form u t v h).z) v h := by lin1

theorem fc_x : ((E.partH form u t h).cross u).x = lnr (fun h => ((E.partH form u t h).cross u).x) h := by lin1
theorem fc_y : ((E.partH form u t h).cross u).y = lnr (fun h => ((E.partH form u t h).cross u).y) h := by lin1
theorem fc_z : ((E.partH form u t h).cross u).z = lnr (fun h => ((E.partH form u t h).cross u).z) h := by lin1

theorem tr_x : (E.tq form u t e1 e1).x + (E.tq form u t e2 e2).x + (E.tq form u t e3 e3).x = 0 := by cases form <;> opn <;> ring
theorem tr_y : (E.tq form u t e1 e1).y + (E.tq form u t e2 e2).y + (E.tq form u t e3 e3).y = 0 := by cases form <;> opn <;> ring
theorem tr_z : (E.tq form u t e1 e1).z + (E.tq form u t e2 e2).z + (E.tq form u t e3 e3).z = 0 := by cases form <;> opn <;> ring

end

/-- The normal of a face. -/
def nm (p q r : V3 ℝ) : V3 ℝ := (q.sub p).cross (r.sub p)

theorem bil_tet (f : V3 ℝ → V3 ℝ → ℝ) (a b c d : V3 ℝ) (hf : f e1 e1 + f e2 e2 + f e3 e3 = 0) :
    bil f a (nm b d c) + bil f b (nm a c d) + bil f c (nm a d b) + bil f d (nm a b c) = 0 := by
  have h : f e3 e3 = -f e1 e1 - f e2 e2 := by linarith
  simp only [bil, nm, V3.cross, V3.sub, h]; ring

theorem lnr_tet (f : V3 ℝ → ℝ) (a b c d : V3 ℝ) : lnr f (nm b d c) + lnr f (nm a c d) + lnr f (nm a d b) + lnr f (nm a b c) = 0 := by
  simp only [lnr, nm, V3.cross, V3.sub]; ring

/-- A sum over the vertices that is additive in the parts vanishes if it vanishes for each tetrahedron. -/
theorem sum_parts (E : Env ℝ) (form : Bool) (u : V3 ℝ) (l : Fin 7 → V3 ℝ → ℝ) (hl : ∀ i v w, l i (v.add w) = l i v + l i w)
    (h4 : ∀ k a b c d m0 m1 m2, l a (E.part form u ⟨k, a, b, d, c, m0, m1, m2⟩) + l b (E.part form u ⟨k, b, a, c, d, m0, m1, m2⟩) +
      l c (E.part form u ⟨k, c, a, d, b, m0, m1, m2⟩) + l d (E.part form u ⟨k, d, a, b, c, m0, m1, m2⟩) = 0) (L : List Tet) (s : Fin 7 → V3 ℝ) :
    ∑ i, l i (E.parts form u i (slots L) (s i)) = ∑ i, l i (s i) := by
  have step : ∀ (t : Slot) (M : List Slot) (s : Fin 7 → V3 ℝ), ∃ s' : Fin 7 → V3 ℝ,
      ∑ i, l i (E.parts form u i (t :: M) (s i)) = ∑ i, l i (E.parts form u i M (s' i)) ∧ ∑ i, l i (s' i) = ∑ i, l i (s i) + l t.v (E.part form u t) := by
    intro t M s
    refine ⟨fun i => cond (t.v == i) ((s i).add (E.part form u t)) (s i), Finset.sum_congr rfl fun i _ => ?_, ?_⟩
    · simp only [Env.parts]; cases (t.v == i) <;> rfl
    · have : ∀ i, l i (cond (t.v == i) ((s i).add (E.part form u t)) (s i)) = l i (s i) + if t.v = i then l i (E.part form u t) else 0 := by
        intro i
        by_cases hi : t.v = i
        · simp [hi, hl]
        · simp [hi]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  induction L generalizing s with
  | nil => rfl
  | cons T L ih =>
    obtain ⟨k, a, b, c, d, m0, m1, m2⟩ := T
    simp only [slots]
    obtain ⟨s1, p1, q1⟩ := step ⟨k, a, b, d, c, m0, m1, m2⟩ (⟨k, b, a, c, d, m0, m1, m2⟩ :: ⟨k, c, a, d, b, m0, m1, m2⟩ :: ⟨k, d, a, b, c, m0, m1, m2⟩ :: slots L) s
    obtain ⟨s2, p2, q2⟩ := step ⟨k, b, a, c, d, m0, m1, m2⟩ (⟨k, c, a, d, b, m0, m1, m2⟩ :: ⟨k, d, a, b, c, m0, m1, m2⟩ :: slots L) s1
    obtain ⟨s3, p3, q3⟩ := step ⟨k, c, a, d, b, m0, m1, m2⟩ (⟨k, d, a, b, c, m0, m1, m2⟩ :: slots L) s2
    obtain ⟨s4, p4, q4⟩ := step ⟨k, d, a, b, c, m0, m1, m2⟩ (slots L) s3
    rw [p1, p2, p3, p4, ih s4]
    linarith [h4 k a b c d m0 m1 m2]

section
variable (E : Env ℝ) (form : Bool) (u : V3 ℝ) (L : List Tet)

local macro "bal " f:term ", " g:term : tactic => `(tactic| (
  have h := sum_parts E form u $f (by intro i v w; simp only [Env.cogr, V3.cross, V3.add, V3.sub, V3.smul]; ring) $g L (fun _ => ⟨0, 0, 0⟩)
  simpa [Env.force, Env.cogr, V3.cross, V3.add, V3.sub, V3.smul] using h))

theorem force_x : ∑ i, (E.force form u i (slots L)).x = 0 := by
  bal (fun _ s => (s.cross u).x), (fun k a b c d m0 m1 m2 => by
    have := lnr_tet (fun h => ((E.partH form u ⟨k, a, b, d, c, m0, m1, m2⟩ h).cross u).x) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d)
    rw [← fc_x, ← fc_x, ← fc_x, ← fc_x] at this; exact this)
theorem force_y : ∑ i, (E.force form u i (slots L)).y = 0 := by
  bal (fun _ s => (s.cross u).y), (fun k a b c d m0 m1 m2 => by
    have := lnr_tet (fun h => ((E.partH form u ⟨k, a, b, d, c, m0, m1, m2⟩ h).cross u).y) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d)
    rw [← fc_y, ← fc_y, ← fc_y, ← fc_y] at this; exact this)
theorem force_z : ∑ i, (E.force form u i (slots L)).z = 0 := by
  bal (fun _ s => (s.cross u).z), (fun k a b c d m0 m1 m2 => by
    have := lnr_tet (fun h => ((E.partH form u ⟨k, a, b, d, c, m0, m1, m2⟩ h).cross u).z) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d)
    rw [← fc_z, ← fc_z, ← fc_z, ← fc_z] at this; exact this)

theorem torque_x : ∑ i, ((E.vtx i).cross (E.cogr (E.force form u i (slots L)))).x = 0 := by
  bal (fun i s => ((E.vtx i).cross (E.cogr (s.cross u))).x), (fun k a b c d m0 m1 m2 => by
    have := bil_tet (fun v h => (E.tq form u ⟨k, a, b, d, c, m0, m1, m2⟩ v h).x) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d) (tr_x _ _ _ _)
    rw [← tq_x, ← tq_x, ← tq_x, ← tq_x] at this; exact this)
theorem torque_y : ∑ i, ((E.vtx i).cross (E.cogr (E.force form u i (slots L)))).y = 0 := by
  bal (fun i s => ((E.vtx i).cross (E.cogr (s.cross u))).y), (fun k a b c d m0 m1 m2 => by
    have := bil_tet (fun v h => (E.tq form u ⟨k, a, b, d, c, m0, m1, m2⟩ v h).y) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d) (tr_y _ _ _ _)
    rw [← tq_y, ← tq_y, ← tq_y, ← tq_y] at this; exact this)
theorem torque_z : ∑ i, ((E.vtx i).cross (E.cogr (E.force form u i (slots L)))).z = 0 := by
  bal (fun i s => ((E.vtx i).cross (E.cogr (s.cross u))).z), (fun k a b c d m0 m1 m2 => by
    have := bil_tet (fun v h => (E.tq form u ⟨k, a, b, d, c, m0, m1, m2⟩ v h).z) (E.vtx a) (E.vtx b) (E.vtx c) (E.vtx d) (tr_z _ _ _ _)
    rw [← tq_z, ← tq_z, ← tq_z, ← tq_z] at this; exact this)
end

/-! ### From the check to the forces -/

/-- One of the four quadruples `0123`, `1236`, `0136`, `1246` is contained in `I`. None of them lies in a plane. -/
def quadOK (I : List (Fin 7)) : Bool :=
  (I.contains 0 && I.contains 1 && I.contains 2 && I.contains 3) || (I.contains 1 && I.contains 2 && I.contains 3 && I.contains 6) ||
  (I.contains 0 && I.contains 1 && I.contains 3 && I.contains 6) || (I.contains 1 && I.contains 2 && I.contains 4 && I.contains 6)

/-- The whole test of a triangle. -/
def Cell.ok (C : Cell) (T : Simplex) : Bool := decide (0 < C.b) && quadOK C.I && [0, 1, 2, 3, 4, 5, 6].all (C.check T)

/-- The vector as a function. -/
def V3.fn (v : V3 ℝ) : Fin 3 → ℝ := ![v.x, v.y, v.z]

/-- The data for the parameters `x`, `z`, `g`, with any factors of the matrices. -/
def envP (x z g : ℝ) (w0 w1 w2 : ℝ) (f : Fin 5 → ℝ) : Env ℝ := ⟨1, x, z, g, fun c d e => c * w0 + d * w1 + e * w2, f⟩

theorem exists_quad {x z g : ℝ} (h : Rough x z g) (h2 : 1 / 2 < x - z) {I : List (Fin 7)} (hI : quadOK I = true) :
    ∃ a ∈ I.toFinset, ∃ b ∈ I.toFinset, ∃ c ∈ I.toFinset, ∃ d ∈ I.toFinset,
      dt (cr (vt x z b - vt x z a) (vt x z c - vt x z a)) (vt x z d - vt x z a) ≠ 0 := by
  obtain ⟨hx, hx1, hz, hz1, -, -⟩ := h
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  have hs : 1 < 2 * x + z := by linarith
  simp only [quadOK, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hI
  simp only [List.mem_toFinset]
  rcases hI with ((⟨⟨⟨i, j⟩, k⟩, l⟩ | ⟨⟨⟨i, j⟩, k⟩, l⟩) | ⟨⟨⟨i, j⟩, k⟩, l⟩) | ⟨⟨⟨i, j⟩, k⟩, l⟩ <;> refine ⟨_, i, _, j, _, k, _, l, ?_⟩ <;>
    simp [dt, cr, vt] <;> intro h0 <;> nlinarith

/-- The parameters lie in the interior of the tetrahedron. -/
def Simplex.In (T : Simplex) (x z g : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < (T.Q : ℝ) ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧ T.Q * x = T.X.a * a + T.X.b * b + T.X.c * c + T.X.d * d ∧
    T.Q * z = T.Z.a * a + T.Z.b * b + T.Z.c * c + T.Z.d * d ∧ T.Q * g = T.G.a * a + T.G.b * b + T.G.c * c + T.G.d * d

/-- The parameters lie in the interior of the tetrahedron, and in the range where the solid has the right shape. -/
def Simplex.Good (T : Simplex) (x z g : ℝ) : Prop := T.In x z g ∧ Rough x z g ∧ 1 / 2 < x - z

/-- **Soundness.** If a triangle passes the test, there are forces at each view on its faces. -/
theorem Cell.loaded {T : Simplex} {C : Cell} (hC : C.ok T = true) {x z g : ℝ} (h : T.Good x z g) {m0 m1 m2 : Bool} (hF : (m0, m1, m2) ∈ C.faces) {w0 w1 w2 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (p0 : m0 = true → 0 < w0) (p1 : m1 = true → 0 < w1) (p2 : m2 = true → 0 < w2) :
    Loaded x z g ((envP x z g w0 w1 w2 0).view C.c0 C.c1 C.c2).fn := by
  obtain ⟨a, b, c, d, hQ, ha, hb, hc, hd, hs, hx, hz, hg⟩ := h.1
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨hb0, hq⟩, hall⟩ := hC
  let ρ : Fin 7 → ℝ := ![w0, w1, w2, a / T.Q, b / T.Q, c / T.Q, d / T.Q]
  have hE : envR T ρ = envP x z g w0 w1 w2 (envR T ρ).fac := by
    simp only [envR, envP, ρ, L4.R, Env.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp
  have hρ : ∀ i, 0 ≤ ρ i := by
    intro i; fin_cases i <;> simp [ρ] <;> first | assumption | positivity
  have R := envRep T C.b ρ
  rw [hE] at R
  set E := envP x z g w0 w1 w2 (envR T ρ).fac with hE'
  have Rf := fun i => R.force C.form (R.view C.c0 C.c1 C.c2) i (slots C.tets)
  have test : ∀ i, forceOK C (envK T C.b) (2 ^ (C.b - 1) * ((2 ^ (C.b * 8320) - 1) / (2 ^ C.b - 1))) (2 ^ (C.b * 640)) i
      ((envK T C.b).force C.form ((envK T C.b).view C.c0 C.c1 C.c2) i (slots C.tets)) = true := by
    intro i
    have := hall i (by fin_cases i <;> simp)
    simpa only [Cell.check, fn_eq, V3.fc_eq, partsK_eq, Env.force] using this
  have hdeg : deg C.form + 1 + 1 ≤ 8 := by cases C.form <;> decide
  have strict : ∀ i ∈ C.I.toFinset, ∀ j, j ≠ i → 0 < (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).dot ((E.vtx i).sub (E.vtx j)) := by
    intro i hi j hj
    have ht := test i
    rw [forceOK, show C.I.contains i = true by simpa using hi, Bool.cond_true, List.all_eq_true] at ht
    have hr := ht j (by fin_cases j <;> simp)
    rw [Kr.fc_eq, show (i == j) = false by simpa using hj.symm, Bool.false_or] at hr
    refine pos_of_rowOK (ρ := ρ) hdeg ((Rf i).dot ((R.vtx i).sub (R.vtx j))) hb0 hr hF hρ p0 p1 p2 ?_ ?_ ?_ ?_ <;> simp [ρ] <;> positivity
  have zero : ∀ i, i ∉ C.I.toFinset → (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).fn = 0 := by
    intro i hi
    have ht := test i
    rw [forceOK, show C.I.contains i = false by simpa using hi, Bool.cond_false, decide_eq_true_eq] at ht
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
    have hd' : deg C.form + 1 ≤ 8 := by omega
    obtain ⟨r1, r2, r3⟩ := Rf i
    rw [Rk, t1] at r1; rw [Rk, t2] at r2; rw [Rk, t3] at r3
    rw [V3.fn, r1.eq_zero hb0 (separates hd') t4, r2.eq_zero hb0 (separates hd') t5, r3.eq_zero hb0 (separates hd') t6]
    ext k; fin_cases k <;> rfl
  have ev : ∀ i, vt x z i = (E.vtx i).fn := by intro i; fin_cases i <;> rfl
  have ec : ∀ v : V3 ℝ, cog g v.fn = (E.cogr v).fn := by
    
    intro v; ext k; fin_cases k
    · show (1 + 2 * g) * v.x - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.x - g * (v.x + v.y + v.z); ring
    · show (1 + 2 * g) * v.y - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.y - g * (v.x + v.y + v.z); ring
    · show (1 + 2 * g) * v.z - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.z - g * (v.x + v.y + v.z); ring
  have ex : ∀ v w : V3 ℝ, cr v.fn w.fn = (v.cross w).fn := by intro v w; ext k; fin_cases k <;> simp [cr, V3.fn, V3.cross]
  change Loaded x z g (E.view C.c0 C.c1 C.c2).fn
  refine ⟨C.I.toFinset, fun i => (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).fn, fun i _ => ?_, fun i hi j hj => ?_, ?_, ?_, exists_quad h.2.1 h.2.2 hq⟩
  · simp only [dt, V3.fn, Env.force, V3.cross]; simp; ring
  · have := strict i hi j hj
    rw [ev, ev]
    simp only [V3.dot, V3.sub] at this
    simp [dt, V3.fn]; linarith
  · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => zero i hi]
    ext k; rw [Finset.sum_apply]
    fin_cases k
    exacts [force_x E C.form _ C.tets, force_y E C.form _ C.tets, force_z E C.form _ C.tets]
  · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp only [zero i hi]; ext k; fin_cases k <;> simp [cr, cog]]
    ext k; rw [Finset.sum_apply]
    simp only [ev, ec, ex]
    fin_cases k
    exacts [torque_x E C.form _ C.tets, torque_y E C.form _ C.tets, torque_z E C.form _ C.tets]

/-! ### The cones -/

/-- The corners as functions. -/
def corF (x z : ℝ) (c : Cor) : Fin 3 → ℝ := ((envP x z 0 0 0 0 0).cor c).fn

theorem view_fn (x z g w0 w1 w2 : ℝ) (f : Fin 5 → ℝ) (c0 c1 c2 : Cor) :
    ((envP x z g w0 w1 w2 f).view c0 c1 c2).fn = w0 • corF x z c0 + w1 • corF x z c1 + w2 • corF x z c2 := by
  have h : ∀ c, (envP x z g w0 w1 w2 f).cor c = (envP x z 0 0 0 0 0).cor c := fun c => by cases c <;> rfl
  simp only [Env.view, h, corF]
  ext k; fin_cases k <;> simp [envP, V3.fn, V3.add, V3.smul]

section
variable {T : Simplex} {C : Cell} {x z g : ℝ} (hC : C.ok T = true)
include hC

theorem on3 (hF : (true, true, true) ∈ C.faces) (h : T.Good x z g) : On3 (Loaded x z g) (corF x z C.c0) (corF x z C.c1) (corF x z C.c2) := by
  intro l m n hl hm hn
  have := C.loaded hC h hF hl.le hm.le hn.le (fun _ => hl) (fun _ => hm) fun _ => hn
  rwa [view_fn] at this
theorem on01 (hF : (true, true, false) ∈ C.faces) (h : T.Good x z g) : On2 (Loaded x z g) (corF x z C.c0) (corF x z C.c1) := by
  intro l m hl hm
  have := C.loaded hC h hF hl.le hm.le le_rfl (fun _ => hl) (fun _ => hm) (by simp)
  rwa [view_fn, zero_smul, add_zero] at this
theorem on02 (hF : (true, false, true) ∈ C.faces) (h : T.Good x z g) : On2 (Loaded x z g) (corF x z C.c0) (corF x z C.c2) := by
  intro l m hl hm
  have := C.loaded hC h hF hl.le le_rfl hm.le (fun _ => hl) (by simp) fun _ => hm
  rwa [view_fn, zero_smul, add_zero] at this
theorem on12 (hF : (false, true, true) ∈ C.faces) (h : T.Good x z g) : On2 (Loaded x z g) (corF x z C.c1) (corF x z C.c2) := by
  intro l m hl hm
  have := C.loaded hC h hF le_rfl hl.le hm.le (by simp) (fun _ => hl) fun _ => hm
  rwa [view_fn, zero_smul, zero_add] at this
theorem on0c (hF : (true, false, false) ∈ C.faces) (h : T.Good x z g) : On1 (Loaded x z g) (corF x z C.c0) := by
  intro l hl
  have := C.loaded hC h hF hl.le le_rfl le_rfl (fun _ => hl) (by simp) (by simp)
  rwa [view_fn, zero_smul, zero_smul, add_zero, add_zero] at this
theorem on1c (hF : (false, true, false) ∈ C.faces) (h : T.Good x z g) : On1 (Loaded x z g) (corF x z C.c1) := by
  intro l hl
  have := C.loaded hC h hF le_rfl hl.le le_rfl (by simp) (fun _ => hl) (by simp)
  rwa [view_fn, zero_smul, zero_smul, add_zero, zero_add] at this
theorem on2c (hF : (false, false, true) ∈ C.faces) (h : T.Good x z g) : On1 (Loaded x z g) (corF x z C.c2) := by
  intro l hl
  have := C.loaded hC h hF le_rfl le_rfl hl.le (by simp) (by simp) fun _ => hl
  rwa [view_fn, zero_smul, zero_smul, zero_add, zero_add] at this
end

end ThreefoldRigid
