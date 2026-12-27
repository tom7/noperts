module
public import Minimality.OctaTools
public import Minimality.Type29SAT.Core
public import Minimality.SATTree
/-!
# The sign-matrix SAT bridge, shared by the combinatorial types (1): data and semantics

For several of the 7-vertex types the proof ends in a propositional core: a CNF over the signs of
finitely many real numbers, refuted by a checked certificate.  The variables are the signs of

* `det` of three differences of vertices (`V.br`, `V.lv`, `V.mv`),
* `⟨N t, x p - x q⟩`, `det` of three facet normals, and mixed determinants (`V.fv`, `V.nv`, `V.kv`),
* `⟨v e, v f⟩` for the views `v` (`V.tp`, `V.tq`): the 21 differences, then the cross products
  `N s × N t` listed in `Shape.lines`.

The files `SignSAT.Sem`, `Orient`, `Tables`, `Rows` prove, once for all types, that the clauses of such
a core hold for every polytope of the type.  What distinguishes a type is only DATA, collected in the
class `Shape`: the facets, the line views, the orientations of vertex triples in a facet, the diagonals
of the quadrilaterals, and two route tables that say how each sign is found.

How a type uses the bridge (see `Type29.SAT.Shape`):

* its file `Shape.lean` defines `shape : Shape`, and proves the four check classes `ShapeOK`,
  `OriTabOK`, `TabOK`, `LinesOK`, each field by one `decide +kernel`;
* the same file proves `OriOK g` (the orientations hold) from the chirality of the type;
* every other file of the type that needs the bridge says `attribute [local instance] shape`.

`shape` is a LOCAL instance on purpose.  `rho g`, `rowOK3` and the rest find the shape by instance
search, so a global instance would let a file that imports two types take the wrong one silently.
With local instances such a file sees no shape unless it names one.

This file: the class `Shape`, the real data `Geo`, the truth assignment `rho` read off the real data,
and the clause schemas that hold for it (`row4`, `row3`, `cramer`, `line`, the gates, the
alternations, and the lexicographic families).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open scoped RealInnerProductSpace
open Classical
namespace Minimality.SignSAT
open Minimality.H29.SAT Minimality.SATTree

/-- Route of one key of the triple table: how to find the sign of `det` of three differences. -/
inductive Rt where
  /-- linearly dependent: the determinant is identically 0 -/
  | zc
  /-- all three differences lie in the plane of the facet `T` -/
  | zq (T : Nat)
  /-- two of them, the edges `x` and `y`, lie in the plane of the facet `T`: orientation there times a facing -/
  | fac (T x y o oi : Nat)
  /-- `c` times the bracket of `p q r s`, with `p q r` on the facet `T` and `s` off it -/
  | b4 (T p q r s : Nat) (c : Int)
  /-- `c` times the atom `v` -/
  | at (v : V) (c : Int)
/-- Route of one key of the normal table: an atom, or a known sign from an edge `p q` of two of the facets. -/
inductive Nr where
  | atom
  | rot (i p q r' s' : Nat)

/-- The data of a combinatorial type with triangular and quadrilateral facets on the vertices `0..6`. -/
class Shape where
  /-- number of facets -/
  nF : Nat
  /-- vertex sets of the facets, increasing -/
  faces : List (List Nat)
  /-- line view number `i`, view `21 + i`, is `N s × N t` for the `i`-th pair `(s, t)` -/
  lines : List (Nat × Nat)
  /-- `((T, p, q, r), ±1)`, `p < q < r`: the sign of `det (x q - x p) (x r - x p) (N T)` -/
  oriTab : List ((Nat × Nat × Nat × Nat) × Int)
  /-- the keys of `oriTab`, in all orders, with orientation `1`, as bits (see `oriCode`) -/
  oriPos : Nat
  /-- the same for orientation `-1` -/
  oriNeg : Nat
  /-- `(T, a, b, c, d)`: the quad `T` has the diagonals `a b` and `c d`, `a < b`, `c < d` -/
  quads : List (Nat × Nat × Nat × Nat × Nat)
  /-- how to find the sign of the determinant of three differences -/
  tri : KT Rt
  /-- how to find the sign of the determinant of three normals -/
  nl : KT Nr
variable [Shape]

/-- The number of views. -/
def nV : Nat := 21 + Shape.lines.length

/-- The real data: seven points and the facet normals. -/
structure Geo where
  x : Nat → ℝ³
  N : Nat → ℝ³
  /-- the tope variable `Tp e mask sig`, set by the wiring to `TpSem` -/
  tpv : Nat → Nat → Nat → Bool

/-- The 21 differences: `edgeOf e = (a, b)` with `a < b`, in the order of the encoder. -/
def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
/-- First end of edge `e`. -/
def EA (e : Nat) : Nat := (edges.getD e (0, 0)).1
/-- Second end of edge `e`. -/
def EB (e : Nat) : Nat := (edges.getD e (0, 0)).2
/-- Index of the edge `a < b`. -/
def EI (a b : Nat) : Nat := edges.idxOf (a, b)
/-- The difference `x_a - x_b` of edge `e`. -/
def Geo.dv (g : Geo) (e : Nat) : ℝ³ := g.x (EA e) - g.x (EB e)
/-- View `e`: a difference, or the cross product of two facet normals. -/
noncomputable def Geo.vv (g : Geo) (e : Nat) : ℝ³ :=
  if e < 21 then g.dv e else
    cross (g.N (Shape.lines.getD (e - 21) (0, 0)).1) (g.N (Shape.lines.getD (e - 21) (0, 0)).2)
/-- Depth difference of points `a`, `b` at view `e`. -/
noncomputable def Geo.z (g : Geo) (e a b : Nat) : ℝ := ⟪g.vv e, g.x a - g.x b⟫

/-- The real number whose sign an atom names. -/
noncomputable def Geo.atom (g : Geo) : V → ℝ
  | .br a b c d => det3 (g.x b - g.x a) (g.x c - g.x a) (g.x d - g.x a)
  | .lv a b c p q => det3 (g.x b - g.x a) (g.x c - g.x a) (g.x p - g.x q)
  | .mv e f h => det3 (g.dv e) (g.dv f) (g.dv h)
  | .fv t p q => ⟪g.N t, g.x p - g.x q⟫
  | .nv r s t => det3 (g.N r) (g.N s) (g.N t)
  | .kv t e f => det3 (g.dv e) (g.dv f) (g.N t)
  | _ => 0

/-- The weak alternations along a cycle: positions `a < b < c < d`, both parities, as
`(p1, p2, q1, q2)` with `p` at least `q`.  The enumeration of `failVar` of the encoder. -/
def alts (c : List Nat) : List (Nat × Nat × Nat × Nat) :=
  let k := c.length
  (List.range k).flatMap fun a => (List.range' (a + 1) (k - (a + 1))).flatMap fun b =>
    (List.range' (b + 1) (k - (b + 1))).flatMap fun e => (List.range' (e + 1) (k - (e + 1))).flatMap fun d =>
      [(c.getD a 0, c.getD e 0, c.getD b 0, c.getD d 0),
       (c.getD b 0, c.getD d 0, c.getD a 0, c.getD e 0)]

/-- The four weak inequalities of an alternation at view `e`. -/
noncomputable def Geo.yB (g : Geo) (e p1 p2 q1 q2 : Nat) : Bool :=
  decide (0 ≤ g.z e p1 q1 ∧ 0 ≤ g.z e p1 q2 ∧ 0 ≤ g.z e p2 q1 ∧ 0 ≤ g.z e p2 q2)

/-- The sign `eps = +-1` of a lex row (`ep = 1` is `+1`). -/
def epR (ep : Nat) : ℝ := if ep = 1 then 1 else -1

/-- `lexLt`: the depth of `p` is lex less than that of `q`: `z e p q < 0`, or it is `0` and `eps * z d p q < 0`. -/
noncomputable def Geo.lexLt (g : Geo) (e d ep p q : Nat) : Prop :=
  g.z e p q < 0 ∨ (g.z e p q = 0 ∧ epR ep * g.z d p q < 0)

/-- The four pairs of an alternation are not lex less-than. -/
noncomputable def Geo.yL (g : Geo) (e d ep p1 p2 q1 q2 : Nat) : Bool :=
  decide (¬ g.lexLt e d ep p1 q1 ∧ ¬ g.lexLt e d ep p1 q2 ∧ ¬ g.lexLt e d ep p2 q1 ∧ ¬ g.lexLt e d ep p2 q2)

/-- **The truth assignment read off the real data.** -/
noncomputable def rho (g : Geo) : V → Bool
  | .tru => true
  | .gate sa a sb b => (sa == rho g a) && (sb == rho g b)
  | .ng a => decide (g.atom a < 0)
  | .tpv e m s => g.tpv e m s
  | .tp e f => decide (0 < ⟪g.vv e, g.vv f⟫)
  | .tq e f => decide (⟪g.vv e, g.vv f⟫ < 0)
  | .yv e p1 p2 q1 q2 => g.yB e p1 p2 q1 q2
  | .fail e c => (alts c).any fun t => g.yB e t.1 t.2.1 t.2.2.1 t.2.2.2
  | .ltl e d ep p q => decide (g.lexLt e d ep p q)
  | .yl e d ep _ p1 p2 q1 q2 => g.yL e d ep p1 p2 q1 q2
  | .faill e d ep c => (alts c).any fun t => g.yL e d ep t.1 t.2.1 t.2.2.1 t.2.2.2
  | v => decide (0 < g.atom v)

theorem rho_proper (g : Geo) : Proper (rho g) := by simp [Proper, rho]
theorem rho_gateOK (g : Geo) : GateOK (rho g) := fun sa a sb b => by simp [rho, evalL]

/-- **An atom has its three valued sign**, zero or not: no genericity hypothesis. -/
theorem Sg3_atomG (g : Geo) {v : V} (hv : rho g v = decide (0 < g.atom v)) :
    Sg3 (rho g) (atomS v) (g.atom v) := Sg3_atom hv (by simp [rho])

/-- The tables of the encoder: entries of sorted triples of edges and of facets, and the facing `Fup t p q`. -/
structure Tab where
  tri : Nat → Nat → Nat → S3
  nl : Nat → Nat → Nat → S3
  fup : Nat → Nat → Nat → S3

/-- `EntOK`: the three tables tell the truth about the real data on the keys that are used. -/
structure EntOK (T : Tab) (g : Geo) (ut un uf : Nat → Nat → Nat → Prop) where
  ent : ∀ a b c, ut a b c → Sg3 (rho g) (T.tri a b c) (det3 (g.dv a) (g.dv b) (g.dv c))
  nl : ∀ a b c, un a b c → Sg3 (rho g) (T.nl a b c) (det3 (g.N a) (g.N b) (g.N c))
  fup : ∀ t p q, uf t p q → Sg3 (rho g) (T.fup t p q) ⟪g.N t, g.x p - g.x q⟫

/-- Three valued sign of `⟪vv e, vv f⟫`. -/
def Tt (e f : Nat) : S3 :=
  if e = f then (if e < 21 then (ltrue, lfalse) else ((true, .tp e e), lfalse))
  else if e < f then ((true, .tp e f), (true, .tq e f)) else ((true, .tp f e), (true, .tq f e))

/-- `Tt` tells the truth at nonzero views. -/
theorem Sg3_Tt (g : Geo) (e f : Nat) (hv : e = f → e < 21 → g.vv e ≠ 0) : Sg3 (rho g) (Tt e f) ⟪g.vv e, g.vv f⟫ := by
  unfold Tt
  by_cases h1 : e = f
  · subst h1
    rw [ite_eq_left rfl]
    by_cases h21 : e < 21
    · rw [ite_eq_left h21]
      have : 0 < ⟪g.vv e, g.vv e⟫ := real_inner_self_pos.mpr (hv rfl h21)
      have h3 : ¬ ⟪g.vv e, g.vv e⟫ < 0 := not_lt.mpr this.le
      simp only [Sg3, ltrue, lfalse, evalL, rho, this, h3, iff_true, iff_false]
      simp
    · rw [ite_eq_right h21]
      have h3 : ¬ ⟪g.vv e, g.vv e⟫ < 0 := not_lt.mpr real_inner_self_nonneg
      simp [Sg3, lfalse, evalL, rho]
  · rw [ite_eq_right h1]
    by_cases h2 : e < f
    · rw [ite_eq_left h2]; simp [Sg3, evalL, rho]
    · rw [ite_eq_right h2]
      have := real_inner_comm (g.vv e) (g.vv f)
      simp [Sg3, evalL, rho, this]

/-- Zero as a three valued sign. -/
theorem Sg3_zeroG (g : Geo) : Sg3 (rho g) zeroS 0 := Sg3_zero (rho_proper g)

omit [Shape] in
/-- Inner product in coordinates. -/
theorem inn3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

omit [Shape] in
/-- Four vectors of 3-space: the Cramer relation against any `w` (circuit orthogonality of a row, and
Cramer on four normals). -/
theorem four_dep (a b c d w : ℝ³) :
    det3 b c d * ⟪w, a⟫ + -det3 a c d * ⟪w, b⟫ + det3 a b d * ⟪w, c⟫ + -det3 a b c * ⟪w, d⟫ = 0 := by
  simp only [det3_expand, inn3]; ring

/-- Schema `row4`: row `e` of the sign matrix is orthogonal to the circuit of four differences. -/
def row4 (T : Tab) (e f0 f1 f2 f3 : Nat) : List (List Lit) :=
  z4 (mul3 (T.tri f1 f2 f3) (Tt e f0)) (mul3 (negS (T.tri f0 f2 f3)) (Tt e f1))
    (mul3 (T.tri f0 f1 f3) (Tt e f2)) (mul3 (negS (T.tri f0 f1 f2)) (Tt e f3))

/-- **Soundness of `row4`.** -/
theorem row4_sound {T : Tab} {g : Geo} {ut un uf : Nat → Nat → Nat → Prop} (h : EntOK T g ut un uf)
    (e f0 f1 f2 f3 : Nat) (hv : e < 21 → g.vv e ≠ 0)
    (hd : ∀ f < 21, g.vv f = g.dv f) (h0 : f0 < 21) (h1 : f1 < 21) (h2 : f2 < 21) (h3 : f3 < 21)
    (u1 : ut f1 f2 f3) (u2 : ut f0 f2 f3) (u3 : ut f0 f1 f3) (u4 : ut f0 f1 f2) :
    ∀ c ∈ row4 T e f0 f1 f2 f3, Holds (rho g) c := by
  have m := fun {t u a b} (x : Sg3 (rho g) t a) (y : Sg3 (rho g) u b) =>
    Sg3.mul3 (rho_proper g) (rho_gateOK g) x y
  have t := fun f (hf : f < 21) => Sg3_Tt g e f (fun h' _ => hv (h' ▸ hf))
  refine z4_sound (m (h.ent _ _ _ u1) (t f0 h0)) (m (h.ent _ _ _ u2).neg (t f1 h1))
    (m (h.ent _ _ _ u3) (t f2 h2)) (m (h.ent _ _ _ u4).neg (t f3 h3)) ?_
  rw [hd f0 h0, hd f1 h1, hd f2 h2, hd f3 h3]
  have := four_dep (g.dv f0) (g.dv f1) (g.dv f2) (g.dv f3) (g.vv e)
  simp only [real_inner_comm] at this ⊢
  linarith

/-- Three valued sign of depth at `a` minus depth at `b`, at view `e` (`ordS` of the encoder). -/
def ordS (e a b : Nat) : S3 := if a < b then Tt e (EI a b) else negS (Tt e (EI b a))

omit [Shape] in
theorem EI_lt21 : ∀ a < 7, ∀ b < 7, a < b → EI a b < 21 := by decide

/-- `ordS` tells the truth.  The view is only required to be nonzero when it is an edge (`e < 21`). -/
theorem Sg3_ordS (g : Geo) (e a b : Nat) (hv : e < 21 → g.vv e ≠ 0) (hab : a ≠ b) (ha : a < 7) (hb : b < 7)
    (hd : ∀ a b, a < b → b < 7 → g.vv (EI a b) = g.x a - g.x b) :
    Sg3 (rho g) (ordS e a b) (g.z e a b) := by
  unfold ordS Geo.z
  split_ifs with h
  · have := Sg3_Tt g e (EI a b) (fun h' _ => hv (h' ▸ EI_lt21 a ha b hb h))
    rwa [hd a b h hb] at this
  · have hlt : b < a := by omega
    have := (Sg3_Tt g e (EI b a) (fun h' _ => hv (h' ▸ EI_lt21 b hb a ha hlt))).neg
    rw [hd b a hlt ha, ← inner_neg_right, neg_sub] at this
    exact this

/-- Schema `row3`: the three depth differences of `a, b, c` add to 0. -/
def row3 (e a b c : Nat) : List (List Lit) := z4 (ordS e a b) (ordS e b c) (ordS e c a) zeroS

/-- **Soundness of `row3`.** -/
theorem row3_sound {g : Geo} (e a b c : Nat) (hv : e < 21 → g.vv e ≠ 0)
    (hd : ∀ a b, a < b → b < 7 → g.vv (EI a b) = g.x a - g.x b)
    (ha : a < 7) (hb : b < 7) (hc : c < 7) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    ∀ cl ∈ row3 e a b c, Holds (rho g) cl := by
  refine z4_sound (Sg3_ordS g e a b hv h1 ha hb hd) (Sg3_ordS g e b c hv h2 hb hc hd)
    (Sg3_ordS g e c a hv h3 hc ha hd) (Sg3_zeroG g) ?_
  simp only [Geo.z, ← inner_add_right]
  simp

/-- Schema `cramer`: four normals against one difference. -/
def cramer (T : Tab) (a b c d p q : Nat) : List (List Lit) :=
  z4 (mul3 (T.nl b c d) (T.fup a p q)) (negS (mul3 (T.nl a c d) (T.fup b p q)))
    (mul3 (T.nl a b d) (T.fup c p q)) (negS (mul3 (T.nl a b c) (T.fup d p q)))

/-- **Soundness of `cramer`.** -/
theorem cramer_sound {T : Tab} {g : Geo} {ut un uf : Nat → Nat → Nat → Prop} (h : EntOK T g ut un uf)
    (a b c d p q : Nat) (u1 : un b c d) (u2 : un a c d) (u3 : un a b d) (u4 : un a b c)
    (f1 : uf a p q) (f2 : uf b p q) (f3 : uf c p q) (f4 : uf d p q) :
    ∀ cl ∈ cramer T a b c d p q, Holds (rho g) cl := by
  have m := fun {t u r s} (x : Sg3 (rho g) t r) (y : Sg3 (rho g) u s) =>
    Sg3.mul3 (rho_proper g) (rho_gateOK g) x y
  refine z4_sound (m (h.nl _ _ _ u1) (h.fup _ _ _ f1)) (m (h.nl _ _ _ u2) (h.fup _ _ _ f2)).neg
    (m (h.nl _ _ _ u3) (h.fup _ _ _ f3)) (m (h.nl _ _ _ u4) (h.fup _ _ _ f4)).neg ?_
  have := four_dep (g.N a) (g.N b) (g.N c) (g.N d) (g.x p - g.x q)
  simp only [real_inner_comm] at this ⊢
  linarith

omit [Shape] in
/-- The line relation, real form: for `d1, d2` in the plane of the normal `A`, with
`D = det(d1, d2, A)`, the view `A × B` is a combination of `d1`, `d2`. -/
private theorem line_id (A B d1 d2 w : ℝ³) (h1 : ⟪A, d1⟫ = 0) (h2 : ⟪A, d2⟫ = 0) :
    det3 d1 d2 A * ⟪w, cross A B⟫ = ⟪A, A⟫ * (⟪B, d1⟫ * ⟪w, d2⟫ - ⟪B, d2⟫ * ⟪w, d1⟫) := by
  have e := (-(⟪w, d2⟫ * ⟪A, B⟫ - ⟪w, A⟫ * ⟪d2, B⟫))
  simp only [det3_expand, inn3, cross_apply_zero, cross_apply_one, cross_apply_two] at h1 h2 ⊢
  linear_combination
    (-((w 0 * d2 0 + w 1 * d2 1 + w 2 * d2 2) * (A 0 * B 0 + A 1 * B 1 + A 2 * B 2) -
      (w 0 * A 0 + w 1 * A 1 + w 2 * A 2) * (d2 0 * B 0 + d2 1 * B 1 + d2 2 * B 2))) * h1 +
    ((w 0 * d1 0 + w 1 * d1 1 + w 2 * d1 2) * (A 0 * B 0 + A 1 * B 1 + A 2 * B 2) -
      (w 0 * A 0 + w 1 * A 1 + w 2 * A 2) * (d1 0 * B 0 + d1 1 * B 1 + d1 2 * B 2)) * h2

/-- Schema `line`: the line view `L` of facets `a`, `b` in terms of two differences `e1`, `e2` of
facet `a` (`addLineRel`).  `kp` is the sign `kap > 0` of the encoder. -/
def lineS (T : Tab) (r L b e1 e2 : Nat) (kp : Bool) : List (List Lit) :=
  z4 (if kp then negS (Tt r L) else Tt r L) (mul3 (T.fup b (EA e1) (EB e1)) (Tt r e2))
    (negS (mul3 (T.fup b (EA e2) (EB e2)) (Tt r e1))) zeroS

/-- **Soundness of `line`**: `σ = ±1` is the side, `vv L = σ (N a × N b)`, and `kp` says the sign of
`σ D`, `D = det(d1, d2, N a)` (a kappa of the facet `a`). -/
theorem line_sound {T : Tab} {g : Geo} {ut un uf : Nat → Nat → Nat → Prop} (h : EntOK T g ut un uf) {r L a b e1 e2 : Nat} {kp : Bool} {σ : ℝ}
    (hσ : σ * σ = 1) (hv : r < 21 → g.vv r ≠ 0) (hL21 : 21 ≤ L) (he1 : e1 < 21) (he2 : e2 < 21) (hL : g.vv L = σ • cross (g.N a) (g.N b))
    (hd1 : g.vv e1 = g.dv e1) (hd2 : g.vv e2 = g.dv e2)
    (h1 : ⟪g.N a, g.dv e1⟫ = 0) (h2 : ⟪g.N a, g.dv e2⟫ = 0) (hA : g.N a ≠ 0)
    (f1 : uf b (EA e1) (EB e1)) (f2 : uf b (EA e2) (EB e2))
    (hk : if kp then 0 < σ * det3 (g.dv e1) (g.dv e2) (g.N a)
      else σ * det3 (g.dv e1) (g.dv e2) (g.N a) < 0) :
    ∀ cl ∈ lineS T r L b e1 e2 kp, Holds (rho g) cl := by
  set D := det3 (g.dv e1) (g.dv e2) (g.N a) with hD
  set w := g.vv r with hw
  have AA : 0 < ⟪g.N a, g.N a⟫ := real_inner_self_pos.mpr hA
  have id0 := line_id (g.N a) (g.N b) (g.dv e1) (g.dv e2) w h1 h2
  have hX : ⟪w, g.vv L⟫ = σ * ⟪w, cross (g.N a) (g.N b)⟫ := by rw [hL, real_inner_smul_right]
  have sX := Sg3_Tt g r L (fun h' h21 => absurd (h' ▸ h21) (not_lt.mpr hL21))
  have m := fun {t u a b} (x : Sg3 (rho g) t a) (y : Sg3 (rho g) u b) =>
    Sg3.mul3 (rho_proper g) (rho_gateOK g) x y
  have sA := m (h.fup _ _ _ f1) (Sg3_Tt g r e2 (fun h' _ => hv (h' ▸ he2)))
  have sB := (m (h.fup _ _ _ f2) (Sg3_Tt g r e1 (fun h' _ => hv (h' ▸ he1)))).neg
  rw [hd2] at sA
  rw [hd1] at sB
  have dv1 : g.x (EA e1) - g.x (EB e1) = g.dv e1 := rfl
  have dv2 : g.x (EA e2) - g.x (EB e2) = g.dv e2 := rfl
  rw [dv1] at sA
  rw [dv2] at sB
  have key : D * (σ * ⟪w, g.vv L⟫) / ⟪g.N a, g.N a⟫ =
      ⟪g.N b, g.dv e1⟫ * ⟪w, g.dv e2⟫ + -(⟪g.N b, g.dv e2⟫ * ⟪w, g.dv e1⟫) := by
    rw [hX, show D * (σ * (σ * ⟪w, cross (g.N a) (g.N b)⟫)) =
      (σ * σ) * (D * ⟪w, cross (g.N a) (g.N b)⟫) by ring, hσ, one_mul, id0]
    field_simp
    ring
  have k2 := key
  rw [real_inner_self_eq_norm_sq, hw] at k2
  cases kp with
  | true =>
    have hp : 0 < σ * D := by simpa using hk
    have c0 : 0 < σ * D / ⟪g.N a, g.N a⟫ := div_pos hp AA
    refine z4_sound (by simpa using (sX.scale c0).neg) sA sB (Sg3_zeroG g) ?_
    linear_combination (-1 : ℝ) * k2
  | false =>
    have hp : σ * D < 0 := by simpa using hk
    have c0 : 0 < -(σ * D) / ⟪g.N a, g.N a⟫ := div_pos (by linarith) AA
    refine z4_sound (by simpa using sX.scale c0) sA sB (Sg3_zeroG g) ?_
    linear_combination (-1 : ℝ) * k2
/-- Family 20: the three clauses of `y = a and b`, with `y = andL a b`.  Each holds. -/
theorem gate_rows (g : Geo) (a b : Lit) :
    Holds (rho g) [(andL a b).neg, a] ∧ Holds (rho g) [(andL a b).neg, b] ∧
    Holds (rho g) [andL a b, a.neg, b.neg] := by
  have e := evalL_andL (rho_proper g) (rho_gateOK g) a b
  have n1 := evalL_neg (rho g) (andL a b)
  have n2 := evalL_neg (rho g) a
  have n3 := evalL_neg (rho g) b
  unfold Holds
  cases ha : evalL (rho g) a <;> cases hb : evalL (rho g) b <;> simp [e, n1, n2, n3, ha, hb]

/-- Family 21: an atom is not both positive and negative. -/
theorem sign_excl (g : Geo) (v : V) (hv : rho g v = decide (0 < g.atom v)) :
    Holds (rho g) [(false, v), (false, V.ng v)] := by
  by_cases h : 0 < g.atom v
  · refine ⟨(false, V.ng v), by simp, ?_⟩
    have : ¬ g.atom v < 0 := not_lt.mpr h.le
    simp [evalL, rho, this]
  · refine ⟨(false, v), by simp, ?_⟩
    simp [evalL, hv, h]

/-- Family 11: `tp e f` and `tq e f` are not both true. -/
theorem texcl (g : Geo) (e f : Nat) : Holds (rho g) [(false, V.tp e f), (false, V.tq e f)] := by
  by_cases h : 0 < ⟪g.vv e, g.vv f⟫
  · refine ⟨(false, V.tq e f), by simp, ?_⟩
    have : ¬ ⟪g.vv e, g.vv f⟫ < 0 := not_lt.mpr h.le
    simp [evalL, rho, this]
  · refine ⟨(false, V.tp e f), by simp, ?_⟩
    simp [evalL, rho, h]

/-- Family 15: `y` implies each of the four weak inequalities `geL`; `geL e a b` is the negation of the
`< 0` literal of `ordS e a b`. -/
theorem y_rows (g : Geo) (e p1 p2 q1 q2 : Nat) (hv : e < 21 → g.vv e ≠ 0)
    (hd : ∀ a b, a < b → b < 7 → g.vv (EI a b) = g.x a - g.x b)
    (h1 : p1 < 7) (h2 : p2 < 7) (h3 : q1 < 7) (h4 : q2 < 7)
    (n1 : p1 ≠ q1) (n2 : p1 ≠ q2) (n3 : p2 ≠ q1) (n4 : p2 ≠ q2) :
    ∀ (a b : Nat), ((a = p1 ∧ b = q1) ∨ (a = p1 ∧ b = q2) ∨ (a = p2 ∧ b = q1) ∨ (a = p2 ∧ b = q2)) →
      Holds (rho g) [(false, V.yv e p1 p2 q1 q2), (ordS e a b).2.neg] := by
  intro a b hab
  have key : ∀ a b, a ≠ b → a < 7 → b < 7 → (0 ≤ g.z e a b ∨ ¬ (0 ≤ g.z e a b)) →
      (0 ≤ g.z e a b → evalL (rho g) (ordS e a b).2.neg = true) := by
    intro a b hne ha hb _ hz
    have s := Sg3_ordS g e a b hv hne ha hb hd
    rw [evalL_neg]
    have : evalL (rho g) (ordS e a b).2 = false := by
      rw [← Bool.not_eq_true]; intro c; exact absurd (s.2.mp c) (not_lt.mpr hz)
    simp [this]
  by_cases hy : rho g (V.yv e p1 p2 q1 q2) = true
  · have hy' : g.yB e p1 p2 q1 q2 = true := hy
    simp only [Geo.yB, decide_eq_true_eq] at hy'
    obtain ⟨y1, y2, y3, y4⟩ := hy'
    refine ⟨(ordS e a b).2.neg, by simp, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key _ _ n1 h1 h3 (Or.inl y1) y1
    · exact key _ _ n2 h1 h4 (Or.inl y2) y2
    · exact key _ _ n3 h2 h3 (Or.inl y3) y3
    · exact key _ _ n4 h2 h4 (Or.inl y4) y4
  · refine ⟨(false, V.yv e p1 p2 q1 q2), by simp, ?_⟩
    simp only [evalL, Bool.not_eq_true] at hy ⊢
    simp [hy]

/-- Family 16: `fail e c` implies one of its `y` variables (the clause `-v, y1, ..., yn`). -/
theorem failbig (g : Geo) (e : Nat) (c : List Nat) :
    Holds (rho g) ((false, V.fail e c) ::
      (alts c).map fun t => (true, V.yv e t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
  by_cases h : rho g (V.fail e c) = true
  · have h' : ((alts c).any fun t => g.yB e t.1 t.2.1 t.2.2.1 t.2.2.2) = true := h
    obtain ⟨t, ht, hy⟩ := List.any_eq_true.mp h'
    exact ⟨(true, V.yv e t.1 t.2.1 t.2.2.1 t.2.2.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩),
      by simp [evalL, rho, hy]⟩
  · refine ⟨(false, V.fail e c), by simp, ?_⟩
    simp only [Bool.not_eq_true] at h
    simp [evalL, h]

/-! ### The lex families (23, 24, 27), used by the lex rules of core B -/

/-- Three valued sign of `eps * (depth of p minus depth of q)` at view `d`. -/
def ordE (d ep p q : Nat) : S3 := if ep = 1 then ordS d p q else negS (ordS d p q)

/-- `ordE` tells the truth. -/
private theorem Sg3_ordE (g : Geo) (d ep p q : Nat) (hv : d < 21 → g.vv d ≠ 0) (hab : p ≠ q) (hp : p < 7) (hq : q < 7)
    (hd : ∀ a b, a < b → b < 7 → g.vv (EI a b) = g.x a - g.x b) :
    Sg3 (rho g) (ordE d ep p q) (epR ep * g.z d p q) := by
  have s := Sg3_ordS g d p q hv hab hp hq hd
  unfold ordE epR
  by_cases h : ep = 1
  · simp only [h, ite_true, one_mul]; exact s
  · simp only [h, ite_false]
    have := s.neg
    simpa using this

/-- Family 23: the two clauses that force `ltl` when the depth of `p` is lex less than that of `q`. -/
theorem ltl_rows (g : Geo) (e d ep p q : Nat) (hv : e < 21 → g.vv e ≠ 0) (hvd : d < 21 → g.vv d ≠ 0)
    (hd : ∀ a b, a < b → b < 7 → g.vv (EI a b) = g.x a - g.x b)
    (hp : p < 7) (hq : q < 7) (hpq : p ≠ q) :
    Holds (rho g) [(ordS e p q).2.neg, (true, V.ltl e d ep p q)] ∧
    Holds (rho g) [(ordS e p q).1, (ordS e p q).2, (ordE d ep p q).2.neg, (true, V.ltl e d ep p q)] := by
  have sa := Sg3_ordS g e p q hv hpq hp hq hd
  have sb := Sg3_ordE g d ep p q hvd hpq hp hq hd
  have hl : ∀ h : g.lexLt e d ep p q, evalL (rho g) (true, V.ltl e d ep p q) = true := fun h => by
    simp [evalL, rho, h]
  constructor
  · by_cases h : g.z e p q < 0
    · exact ⟨_, by simp, hl (Or.inl h)⟩
    · refine ⟨(ordS e p q).2.neg, by simp, ?_⟩
      rw [evalL_neg]
      have : evalL (rho g) (ordS e p q).2 = false := by
        rw [← Bool.not_eq_true]; intro c; exact h (sa.2.mp c)
      simp [this]
  · by_cases h1 : 0 < g.z e p q
    · exact ⟨(ordS e p q).1, by simp, sa.1.mpr h1⟩
    · by_cases h2 : g.z e p q < 0
      · exact ⟨_, by simp, hl (Or.inl h2)⟩
      · have h0 : g.z e p q = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        by_cases h3 : epR ep * g.z d p q < 0
        · exact ⟨_, by simp, hl (Or.inr ⟨h0, h3⟩)⟩
        · refine ⟨(ordE d ep p q).2.neg, by simp, ?_⟩
          rw [evalL_neg]
          have : evalL (rho g) (ordE d ep p q).2 = false := by
            rw [← Bool.not_eq_true]; intro c; exact h3 (sb.2.mp c)
          simp [this]

/-- Family 24: `yl` implies that none of its four pairs is lex less-than. -/
theorem yl_rows (g : Geo) (e d ep : Nat) (c : List Nat) (p1 p2 q1 q2 p q : Nat)
    (h : (p = p1 ∨ p = p2) ∧ (q = q1 ∨ q = q2)) :
    Holds (rho g) [(false, V.yl e d ep c p1 p2 q1 q2), (false, V.ltl e d ep p q)] := by
  by_cases hy : rho g (V.yl e d ep c p1 p2 q1 q2) = true
  · have hy' : g.yL e d ep p1 p2 q1 q2 = true := hy
    simp only [Geo.yL, decide_eq_true_eq] at hy'
    obtain ⟨y1, y2, y3, y4⟩ := hy'
    refine ⟨(false, V.ltl e d ep p q), by simp, ?_⟩
    have : ¬ g.lexLt e d ep p q := by
      obtain ⟨hp, hq⟩ := h
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
    simp [evalL, rho, this]
  · refine ⟨(false, V.yl e d ep c p1 p2 q1 q2), by simp, ?_⟩
    simp only [evalL, Bool.not_eq_true] at hy ⊢
    simp [hy]

/-- Family 27: `faill` implies one of its `yl` variables. -/
theorem faill_rows (g : Geo) (e d ep : Nat) (c : List Nat) :
    Holds (rho g) ((false, V.faill e d ep c) ::
      (alts c).map fun t => (true, V.yl e d ep c t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
  by_cases h : rho g (V.faill e d ep c) = true
  · have h' : ((alts c).any fun t => g.yL e d ep t.1 t.2.1 t.2.2.1 t.2.2.2) = true := h
    obtain ⟨t, ht, hy⟩ := List.any_eq_true.mp h'
    exact ⟨(true, V.yl e d ep c t.1 t.2.1 t.2.2.1 t.2.2.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩),
      by simp [evalL, rho, hy]⟩
  · refine ⟨(false, V.faill e d ep c), by simp, ?_⟩
    simp only [Bool.not_eq_true] at h
    simp [evalL, h]

end Minimality.SignSAT
