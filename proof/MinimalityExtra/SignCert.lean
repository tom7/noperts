module

public import MinimalityExtra.CombinatorialCube
public import Minimality.SAT.Mask

/-!
# Certificates for solids of a given combinatorial type

A combinatorial type is given by its faces, as sets of vertices, and its edges. For a solid of the type with the outer normals
`n i` consider the signs of the numbers `det (n i, n j, n k)` and `⟪n i × n j, n k × n l⟫`. They satisfy the following clauses
(`Rule`, `Rule.clause`), whatever the solid is:

* `corner`: the sign of the determinant of the normals of the two faces at an edge and a third face at one end of the edge;
* `self`: `⟪n i × n j, n i × n j⟫` is positive;
* `gpn`, `gpw`, `gpm`: three-term relations; `met`: Cramer's rule for `n p × n q`;
* `cyc`: the heights along `n p × n q` do not increase all the way around a closed path of edges;
* `dchi`, `dw`, `gpuu`, `gpum`, `cycu`, `viewu`: the same for the directions `n k × (n p × n q)`, with the signs of
  `det (n p × n q, n i × n j, n k)`;
* `view`: the solid has no inward motion, so no view next to `n p × n q` has a rim with one hill.

So if finitely many of these clauses contradict each other, every solid of the type whose signs in the clauses are not zero has an
inward motion (`hasInwardMotion_of_cert`). For one type, this is a finite computation (`isLocallyRupert_of_cert`).

That the visible part of the solid is bounded by one closed curve is not needed: `view` only looks at the faces next to the rim.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.CubeType MinimalityExtra.LexView Minimality.SAT.Checker

namespace Minimality.SignCert

/-- The number `a` of a pair of different faces, in increasing order. -/
def pairOK (B a : ℕ) : Bool := Nat.blt (a / B) B && Nat.blt (a / B) (a % B)

/-! ### Combinatorial types -/

/-- A combinatorial type of solids. -/
structure CombType where
  /-- the number of faces -/
  faces : ℕ
  /-- the number of vertices -/
  verts : ℕ
  /-- the edges `(x, y, f, g)`, from `x` to `y`, between the faces `f` and `g`, always with `f` on the left or always on the right -/
  edges : List (ℕ × ℕ × ℕ × ℕ)
  /-- the set of vertices of each face, as a bit mask -/
  inc : List ℕ

namespace CombType
variable (T : CombType)

/-- The vertex `v` belongs to the face `f`. -/
def on (f v : ℕ) : Bool := (T.inc.getD f 0).testBit v

/-- The edge `d / 2`, reversed if `d` is odd. -/
def dart (d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let e := T.edges.getD (d / 2) (0, 0, 0, 0)
  bif Nat.beq (d % 2) 0 then e else (e.2.1, e.1, e.2.2.2, e.2.2.1)

/-- `e` is an edge. -/
def edgeOK (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (e.1 < T.verts) && decide (e.2.1 < T.verts) && decide (e.2.2.1 < T.faces) && decide (e.2.2.2 < T.faces) &&
  T.on e.2.2.1 e.1 && T.on e.2.2.1 e.2.1 && T.on e.2.2.2 e.1 && T.on e.2.2.2 e.2.1 &&
  (List.range T.verts).all (fun v => !(T.on e.2.2.1 v && T.on e.2.2.2 v) || Nat.beq v e.1 || Nat.beq v e.2.1) &&
  (List.range T.verts).any (fun v => T.on e.2.2.1 v && !T.on e.2.2.2 v) &&
  (List.range T.verts).any (fun v => T.on e.2.2.2 v && !T.on e.2.2.1 v) &&
  (List.range T.faces).any (fun k => T.on k e.1 && !T.on k e.2.1)

/-- Two edges from the same vertex with a common face, one on its left and one on its right. -/
def link (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.2.2 b.2.2.1 && T.on b.2.2.2 a.1 && !T.on b.2.2.2 a.2.1 &&
  T.on a.2.2.1 b.1 && !T.on a.2.2.1 b.2.1

/-- The edges `s` and `t` are linked. -/
def linked (s t : ℕ) : Bool :=
  [2 * s, 2 * s + 1].any fun a => [2 * t, 2 * t + 1].any fun b => T.link (T.dart a) (T.dart b) || T.link (T.dart b) (T.dart a)

/-- The data describe edges, and every edge except the first is linked to an earlier one. -/
def ok : Bool :=
  T.edges.all T.edgeOK && (List.range T.edges.length).all fun t => Nat.beq t 0 || (List.range t).any fun s => T.linked t s

end CombType

/-- The points `p v` are the vertices of a solid of the type `T`, and its faces have the outer normals `n f`. -/
structure Realizes (T : CombType) (p n : ℕ → ℝ³) (c : ℕ → ℝ) : Prop where
  on : ∀ f < T.faces, ∀ v < T.verts, T.on f v = true → ⟪n f, p v⟫ = c f
  off : ∀ f < T.faces, ∀ v < T.verts, T.on f v = false → ⟪n f, p v⟫ < c f

/-! ### Literals and their values -/

/-- The opposite literal. -/
def ng (a : ℕ) : ℕ := bif Nat.beq (a % 2) 0 then a + 1 else a - 1

/-- The literal `s` (even: positive, odd: negative) of the sorted triple. -/
def tcode (B i j k s : ℕ) : ℕ := 2 * ((i * B + j) * B + k) + s

/-- The literal `det (n i, n j, n k) > 0`. -/
def tl (B i j k : ℕ) : ℕ :=
  bif Nat.ble i j then
    bif Nat.ble j k then tcode B i j k 0 else bif Nat.ble i k then tcode B i k j 1 else tcode B k i j 0
  else
    bif Nat.ble i k then tcode B j i k 1 else bif Nat.ble j k then tcode B j k i 0 else tcode B k j i 1

/-- The literal of two pairs. -/
def qcode (B a b s : ℕ) : ℕ :=
  bif Nat.ble a b then 2 * (B * B * B + (a * (B * B) + b)) + s else 2 * (B * B * B + (b * (B * B) + a)) + s

/-- The literal `⟪n i × n j, n k × n l⟫ > 0`. -/
def ql (B i j k l : ℕ) : ℕ :=
  bif Nat.ble i j then
    bif Nat.ble k l then qcode B (i * B + j) (k * B + l) 0 else qcode B (i * B + j) (l * B + k) 1
  else
    bif Nat.ble k l then qcode B (j * B + i) (k * B + l) 1 else qcode B (j * B + i) (l * B + k) 0

/-- The sorted pair, and 1 if the order was changed. -/
def spair (B i j : ℕ) : ℕ × ℕ := bif Nat.ble i j then (i * B + j, 0) else (j * B + i, 1)

/-- The literal of two pairs and a face. -/
def dcode (B a b m s : ℕ) : ℕ :=
  bif Nat.ble a b then 2 * (B * B * B + B * B * (B * B) + ((a * (B * B) + b) * B + m)) + s
  else 2 * (B * B * B + B * B * (B * B) + ((b * (B * B) + a) * B + m)) + (1 - s)

/-- The literal `det (n i × n j, n k × n l, n m) > 0`; none if the two pairs agree. -/
def dl? (B i j k l m : ℕ) : Option ℕ :=
  bif Nat.beq (spair B i j).1 (spair B k l).1 then none
  else some (dcode B (spair B i j).1 (spair B k l).1 m (((spair B i j).2 + (spair B k l).2) % 2))

/-- The cross product with the number `a` of a pair. -/
noncomputable def pcross (B : ℕ) (n : ℕ → ℝ³) (a : ℕ) : ℝ³ := cross (n (a / B)) (n (a % B))

/-- The number whose sign is the variable `v`. -/
noncomputable def val (B : ℕ) (n : ℕ → ℝ³) (v : ℕ) : ℝ :=
  if v < B * B * B then det3 (n (v / B / B)) (n (v / B % B)) (n (v % B))
  else if v < B * B * B + B * B * (B * B) then
    ⟪pcross B n ((v - B * B * B) / (B * B)), pcross B n ((v - B * B * B) % (B * B))⟫
  else det3 (pcross B n ((v - (B * B * B + B * B * (B * B))) / B / (B * B)))
    (pcross B n ((v - (B * B * B + B * B * (B * B))) / B % (B * B))) (n ((v - (B * B * B + B * B * (B * B))) % B))

/-- The number that is positive if the literal `l` holds. -/
noncomputable def ev (B : ℕ) (n : ℕ → ℝ³) (l : ℕ) : ℝ := if l % 2 = 0 then val B n (l / 2) else -val B n (l / 2)

/-- The signs of a solid. -/
noncomputable def signs (B : ℕ) (n : ℕ → ℝ³) (v : ℕ) : Bool := decide (0 < val B n v)

section
variable {B : ℕ} {n : ℕ → ℝ³}

theorem ev_ng (a : ℕ) : ev B n (ng a) = -ev B n a := by
  unfold ng ev
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have e : Nat.beq (a % 2) 0 = true := by rw [h]; rfl
    rw [e, Bool.cond_true, ite_eq_left h, ite_eq_right (by omega), show (a + 1) / 2 = a / 2 by omega]
  · have e : Nat.beq (a % 2) 0 = false := by rw [h]; rfl
    rw [e, Bool.cond_false, ite_eq_right (by omega : ¬ a % 2 = 0), ite_eq_left (by omega), show (a - 1) / 2 = a / 2 by omega, neg_neg]

theorem ev_neg_of_not_sat {l : ℕ} (h : ¬ Sat (signs B n) l) (h0 : val B n (l / 2) ≠ 0) : ev B n l < 0 := by
  unfold Sat signs at h
  unfold ev
  rcases Nat.mod_two_eq_zero_or_one l with e | e
  · rw [ite_eq_left e]
    simp only [e, beq_self_eq_true, beq_iff_eq, Bool.true_eq, decide_eq_true_eq, not_lt] at h
    exact lt_of_le_of_ne h h0
  · rw [ite_eq_right (by omega)]
    simp only [e, beq_iff_eq, not_lt, ne_eq, one_ne_zero, not_false_eq_true, beq_eq_false_iff_ne.2,
      Bool.false_eq, decide_eq_false_iff_not] at h
    linarith

theorem digit {B x k : ℕ} (hk : k < B) : (x * B + k) / B = x ∧ (x * B + k) % B = k := by
  have h : 0 < B := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt hk, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem digit_lt {B x k y : ℕ} (hk : k < B) (hx : x < y) : x * B + k < y * B := by nlinarith

theorem val_t {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) :
    val B n ((i * B + j) * B + k) = det3 (n i) (n j) (n k) := by
  rw [val, ite_eq_left (digit_lt hk (digit_lt hj hi)), (digit hk).1, (digit hk).2, (digit hj).1, (digit hj).2]

theorem pcross_code {i j : ℕ} (hj : j < B) : pcross B n (i * B + j) = cross (n i) (n j) := by
  rw [pcross, (digit hj).1, (digit hj).2]

theorem val_q {a b : ℕ} (ha : a < B * B) (hb : b < B * B) :
    val B n (B * B * B + (a * (B * B) + b)) = ⟪pcross B n a, pcross B n b⟫ := by
  have h := digit_lt hb ha
  rw [val, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, (digit hb).1, (digit hb).2]

theorem val_d {a b m : ℕ} (hb : b < B * B) (hm : m < B) :
    val B n (B * B * B + B * B * (B * B) + ((a * (B * B) + b) * B + m)) = det3 (pcross B n a) (pcross B n b) (n m) := by
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, (digit hm).1, (digit hm).2,
    (digit hb).1, (digit hb).2]

theorem ev_tcode0 {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) :
    ev B n (tcode B i j k 0) = det3 (n i) (n j) (n k) := by
  rw [ev, tcode, ite_eq_left (by omega), show (2 * ((i * B + j) * B + k) + 0) / 2 = (i * B + j) * B + k by omega, val_t hi hj hk]

theorem ev_tcode1 {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) :
    ev B n (tcode B i j k 1) = -det3 (n i) (n j) (n k) := by
  rw [ev, tcode, ite_eq_right (by omega), show (2 * ((i * B + j) * B + k) + 1) / 2 = (i * B + j) * B + k by omega, val_t hi hj hk]

theorem ev_tl {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) : ev B n (tl B i j k) = det3 (n i) (n j) (n k) := by
  unfold tl
  cases Nat.ble i j <;> cases Nat.ble i k <;> cases Nat.ble j k <;>
    simp only [Bool.cond_true, Bool.cond_false, ev_tcode0, ev_tcode1, hi, hj, hk] <;>
    simp only [Minimality.det3_expand] <;> ring

theorem ev_qcode {i j k l : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) :
    ev B n (qcode B (i * B + j) (k * B + l) 0) = ⟪cross (n i) (n j), cross (n k) (n l)⟫ ∧
    ev B n (qcode B (i * B + j) (k * B + l) 1) = -⟪cross (n i) (n j), cross (n k) (n l)⟫ := by
  unfold qcode ev
  cases Nat.ble (i * B + j) (k * B + l) <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_zero, Nat.mul_div_cancel_left _ two_pos,
      show ∀ x : ℕ, (2 * x + 1) / 2 = x by omega, val_q (digit_lt hl hk) (digit_lt hj hi), pcross_code hl, pcross_code hj, real_inner_comm]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_zero, Nat.mul_div_cancel_left _ two_pos,
      show ∀ x : ℕ, (2 * x + 1) / 2 = x by omega, val_q (digit_lt hj hi) (digit_lt hl hk), pcross_code hl, pcross_code hj]
    exact ⟨rfl, rfl⟩

theorem cross_swap (a b : ℝ³) : cross a b = -cross b a := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem ev_ql {i j k l : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) :
    ev B n (ql B i j k l) = ⟪cross (n i) (n j), cross (n k) (n l)⟫ := by
  unfold ql
  cases Nat.ble i j <;> cases Nat.ble k l <;>
    simp only [Bool.cond_true, Bool.cond_false, ev_qcode, hi, hj, hk, hl]
  · rw [cross_swap (n i), cross_swap (n k), inner_neg_neg]
  · rw [cross_swap (n i), inner_neg_left]
  · rw [cross_swap (n k), inner_neg_right]

theorem ev_ql' {i j k l : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) :
    ev B n (ql B i j k l) = det3 (n k) (n l) (cross (n i) (n j)) := by
  rw [ev_ql hi hj hk hl, real_inner_comm]; rfl

theorem spair_spec {i j : ℕ} (hi : i < B) (hj : j < B) : (spair B i j).1 < B * B ∧
    ((spair B i j).2 = 0 ∧ pcross B n (spair B i j).1 = cross (n i) (n j) ∨
      (spair B i j).2 = 1 ∧ pcross B n (spair B i j).1 = -cross (n i) (n j)) := by
  unfold spair
  cases Nat.ble i j
  · exact ⟨digit_lt hi hj, Or.inr ⟨rfl, by rw [Bool.cond_false, pcross_code hi, cross_swap]⟩⟩
  · exact ⟨digit_lt hj hi, Or.inl ⟨rfl, by rw [Bool.cond_true, pcross_code hj]⟩⟩

theorem ev_dcode {a b m : ℕ} (ha : a < B * B) (hb : b < B * B) (hm : m < B) :
    ev B n (dcode B a b m 0) = det3 (pcross B n a) (pcross B n b) (n m) ∧
    ev B n (dcode B a b m 1) = -det3 (pcross B n a) (pcross B n b) (n m) := by
  unfold dcode ev
  cases Nat.ble a b <;> simp only [Bool.cond_true, Bool.cond_false, Nat.sub_zero, Nat.sub_self, Nat.add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left _ two_pos,
      show ∀ x : ℕ, (2 * x + 1) / 2 = x by omega, val_d ha hm, det3_swap₁₂ (pcross B n a)]
    exact ⟨neg_neg _, rfl⟩
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.mul_div_cancel_left _ two_pos,
      show ∀ x : ℕ, (2 * x + 1) / 2 = x by omega, val_d hb hm]
    exact ⟨rfl, rfl⟩

/-- The value of an optional factor. -/
noncomputable def ev? (B : ℕ) (n : ℕ → ℝ³) : Option ℕ → ℝ
  | none => 0
  | some a => ev B n a

theorem ev?_some (B : ℕ) (n : ℕ → ℝ³) (a : ℕ) : ev? B n (some a) = ev B n a := rfl

theorem ev_dl? {i j k l m : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) (hm : m < B) :
    ev? B n (dl? B i j k l m) = det3 (cross (n i) (n j)) (cross (n k) (n l)) (n m) := by
  obtain ⟨a1, a2⟩ := spair_spec (n := n) hi hj
  obtain ⟨b1, b2⟩ := spair_spec (n := n) hk hl
  have e := ev_dcode (n := n) a1 b1 hm
  unfold dl?
  cases h : Nat.beq (spair B i j).1 (spair B k l).1
  · rw [Bool.cond_false, ev?_some]
    rcases a2 with ⟨a2, a3⟩ | ⟨a2, a3⟩ <;> rcases b2 with ⟨b2, b3⟩ | ⟨b2, b3⟩ <;> rw [a2, b2] <;>
      simp only [Nat.add_zero, Nat.zero_add, Nat.zero_mod, Nat.reduceAdd, Nat.reduceMod, e, a3, b3, det3_neg₁, det3_neg₂, neg_neg]
  · have h := Nat.eq_of_beq_eq_true h
    rw [← h] at b2
    have z : ∀ x y : ℝ³, det3 x x y = 0 := fun x y => by simp only [Minimality.det3_expand]; ring
    rw [Bool.cond_true]
    rcases a2 with ⟨-, a3⟩ | ⟨-, a3⟩ <;> rcases b2 with ⟨-, b3⟩ | ⟨-, b3⟩ <;> rw [a3] at b3 <;>
      first
      | rw [← b3]; simp only [ev?, z, det3_neg₂, neg_zero]
      | rw [b3]; simp only [ev?, z, det3_neg₁, neg_zero]
      | rw [neg_inj.1 b3]; simp only [ev?, z]

/-- `u = n k × (n p × n q)`. -/
theorem ev_du {p q k f h : ℕ} (hp : p < B) (hq : q < B) (hk : k < B) (hf : f < B) (hh : h < B) :
    ev? B n (dl? B p q f h k) = det3 (n f) (n h) (cross (n k) (cross (n p) (n q))) := by
  rw [ev_dl? hp hq hf hh hk]
  simp only [Minimality.det3_expand, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end

/-! ### The clauses -/

/-- The terms `a * b` of a relation "the sum is zero"; `none` stands for the number zero. The clause says that the terms do not all
have the sign `want`. The digits of `m` say for which signs of the factors `a`. -/
def relClause (want : Bool) : List (Option ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | (none, _) :: r, m => relClause want r (m / 2)
  | (some a, b) :: r, m =>
    bif Nat.beq (m % 2) 1 then ng a :: (bif want then ng b else b) :: relClause want r (m / 2)
    else a :: (bif want then b else ng b) :: relClause want r (m / 2)

/-- The value of a relation. -/
noncomputable def total (B : ℕ) (n : ℕ → ℝ³) : List (Option ℕ × ℕ) → ℝ
  | [] => 0
  | t :: r => ev? B n t.1 * ev B n t.2 + total B n r

theorem relClause_sound {B : ℕ} {n : ℕ → ℝ³} (want : Bool) (r : List (Option ℕ × ℕ)) (m : ℕ)
    (h : ∀ l ∈ relClause want r m, ev B n l < 0) :
    0 ≤ (bif want then total B n r else -total B n r) ∧
      (relClause want r m ≠ [] → 0 < (bif want then total B n r else -total B n r)) := by
  induction r generalizing m with
  | nil => cases want <;> simp [relClause, total]
  | cons t r ih =>
    obtain ⟨a | a, b⟩ := t
    · simpa [relClause, total, ev?] using ih (m / 2) h
    · have key : relClause want r (m / 2) ⊆ relClause want ((some a, b) :: r) m ∧
          0 < (bif want then ev B n a * ev B n b else -(ev B n a * ev B n b)) := by
        have e : relClause want ((some a, b) :: r) m = bif Nat.beq (m % 2) 1 then
            ng a :: (bif want then ng b else b) :: relClause want r (m / 2)
          else a :: (bif want then b else ng b) :: relClause want r (m / 2) := rfl
        rw [e] at h ⊢
        cases hb : Nat.beq (m % 2) 1 <;> rw [hb] at h <;> cases want <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_cons, forall_eq_or_imp, ev_ng] at h ⊢ <;>
          refine ⟨fun x hx => by simp [hx], ?_⟩ <;> obtain ⟨h1, h2, -⟩ := h
        · nlinarith
        · exact mul_pos_of_neg_of_neg h1 h2
        · nlinarith
        · nlinarith
      have h1 := (ih (m / 2) fun l hl => h l (key.1 hl)).1
      have h2 := key.2
      have : 0 < (bif want then total B n ((some a, b) :: r) else -total B n ((some a, b) :: r)) := by
        cases want <;> simp only [Bool.cond_true, Bool.cond_false, total, ev?] at h1 h2 ⊢ <;> linarith
      exact ⟨this.le, fun _ => this⟩

/-- A reason for a clause. -/
inductive Rule where
  /-- the edge `d` and a face `k` that contains only its first end -/
  | corner (d k : ℕ)
  | self (i j : ℕ)
  | gpn (x a b c e m : ℕ)
  | gpw (p q i j k l m : ℕ)
  | gpm (p q x i j k m : ℕ)
  | met (p q i j k m : ℕ)
  | cyc (p q : ℕ) (ds : List ℕ)
  | dchi (p q a b i c e m : ℕ)
  | dw (p q a b i c e m : ℕ)
  | gpuu (k p q i j a b m : ℕ)
  | gpum (k p q x i j a m : ℕ)
  | cycu (k p q : ℕ) (ds : List ℕ)
  /-- as `view`, for `n k × (n p × n q)`. The Booleans say whether the face `k` is visible and whether the edge between the faces `p`
  and `q` rises. -/
  | viewu (k p q : ℕ) (ds : List ℕ) (len : ℕ) (sk sw : Bool)
  /-- a rim, with the visible faces on the first side, that descends for `len` steps and then ascends. The Booleans
  say whether the faces `p` and `q` are visible. -/
  | view (p q : ℕ) (ds : List ℕ) (len : ℕ) (sp sq : Bool)

/-- `det (n p, n q, n i)`, where a repeated index gives zero. -/
def tl? (B p q i : ℕ) : Option ℕ := bif Nat.beq i p || Nat.beq i q then none else some (tl B p q i)

/-- The heights along the rim. The literal `lit f g` says that an edge between the faces `f` and `g` rises. -/
def heights (T : CombType) (lit : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: r, len =>
    match lit (T.dart d).2.2.1 (T.dart d).2.2.2 with
    | none => heights T lit r (len - 1)
    | some a => (bif Nat.beq len 0 then ng a else a) :: heights T lit r (len - 1)

/-- A product of two numbers that may be zero. -/
def mul? : Option ℕ → Option ℕ → Option ℕ × ℕ
  | some a, some b => (some a, b)
  | _, _ => (none, 0)

/-- The face `f` is not `k`: the literal that it is hidden (`s = true`) or visible (`s = false`) along `n k × (n p × n q)`. -/
def sideLitU (B k p q f : ℕ) (s : Bool) : List ℕ :=
  bif Nat.beq f k then [] else [bif s then ng (ql B p q f k) else ql B p q f k]

/-- The face `f` is not `p`, `q`: the literal that it is hidden (`s = true`) or visible (`s = false`). -/
def sideLit (B p q f : ℕ) (s : Bool) : List ℕ :=
  bif Nat.beq f p || Nat.beq f q then [] else [bif s then ng (tl B p q f) else tl B p q f]

/-- The clause of a rule. -/
def Rule.clause (T : CombType) : Rule → List ℕ
  | corner d k => [ng (tl T.faces (T.dart d).2.2.1 (T.dart d).2.2.2 k)]
  | self i j => [ql T.faces i j i j]
  | gpn x a b c e m => relClause (Nat.ble 8 m) [(some (tl T.faces x a b), tl T.faces x c e),
      (some (ng (tl T.faces x a c)), tl T.faces x b e), (some (tl T.faces x a e), tl T.faces x b c)] m
  | gpw p q i j k l m => relClause (Nat.ble 8 m) [(some (ql T.faces p q i j), ql T.faces p q k l),
      (some (ng (ql T.faces p q i k)), ql T.faces p q j l), (some (ql T.faces p q i l), ql T.faces p q j k)] m
  | gpm p q x i j k m => relClause (Nat.ble 8 m) [(some (ql T.faces p q x i), tl T.faces x j k),
      (some (ng (ql T.faces p q x j)), tl T.faces x i k), (some (ql T.faces p q x k), tl T.faces x i j)] m
  | met p q i j k m => relClause (Nat.ble 16 m) [(some (tl T.faces i j k), ql T.faces p q p q),
      (tl? T.faces p q i, ng (ql T.faces p q j k)), (tl? T.faces p q j, ql T.faces p q i k),
      (tl? T.faces p q k, ng (ql T.faces p q i j))] m
  | cyc p q ds => ds.map fun d => ng (ql T.faces p q (T.dart d).2.2.1 (T.dart d).2.2.2)
  | view p q ds len _ _ => (ds.flatMap fun d => sideLit T.faces p q (T.dart d).2.2.1 true ++
      sideLit T.faces p q (T.dart d).2.2.2 false) ++
      heights T (fun f g => some (ql T.faces p q f g)) ds len
  | dchi p q a b i c e m => relClause (Nat.ble 8 m) [mul? (dl? T.faces p q a b i) (some (tl T.faces i c e)),
      (some (ng (ql T.faces p q c i)), ql T.faces a b e i), (some (ql T.faces p q e i), ql T.faces a b c i)] m
  | dw p q a b i c e m => relClause (Nat.ble 8 m) [mul? (dl? T.faces p q a b i) (some (ql T.faces p q c e)),
      mul? ((dl? T.faces p q a b c).map ng) (some (ql T.faces p q i e)),
      mul? (dl? T.faces p q a b e) (some (ql T.faces p q i c))] m
  | gpuu k p q i j a b m => relClause (Nat.ble 8 m) [mul? (dl? T.faces p q i j k) (dl? T.faces p q a b k),
      mul? ((dl? T.faces p q i a k).map ng) (dl? T.faces p q j b k), mul? (dl? T.faces p q i b k) (dl? T.faces p q j a k)] m
  | gpum k p q x i j a m => relClause (Nat.ble 8 m) [mul? (dl? T.faces p q x i k) (some (tl T.faces x j a)),
      mul? ((dl? T.faces p q x j k).map ng) (some (tl T.faces x i a)),
      mul? (dl? T.faces p q x a k) (some (tl T.faces x i j))] m
  | cycu k p q ds => ds.filterMap fun d => (dl? T.faces p q (T.dart d).2.2.1 (T.dart d).2.2.2 k).map ng
  | viewu k p q ds len _ _ => (ds.flatMap fun d => sideLitU T.faces k p q (T.dart d).2.2.1 true ++
      sideLitU T.faces k p q (T.dart d).2.2.2 false) ++ heights T (fun f g => dl? T.faces p q f g k) ds len

/-- The edges `ds` form a path from `a` to `b`. -/
def chain (T : CombType) : ℕ → List ℕ → ℕ → Bool
  | a, [], b => Nat.beq a b
  | a, d :: r, b => Nat.blt (d / 2) T.edges.length && Nat.beq (T.dart d).1 a && chain T (T.dart d).2.1 r b

/-- The first vertex of a path. -/
def start (T : CombType) (ds : List ℕ) : ℕ := (T.dart (ds.getD 0 0)).1

/-- The face `f` may be on the side `s` of the rim. -/
def sideOK (p q f : ℕ) (sp sq s : Bool) : Bool :=
  (!Nat.beq f p || (sp == s)) && (!Nat.beq f q || (sq == s))

/-- The edge between the faces `p` and `q` goes up or down as the tilt says (`sw`), at its place in the rim. -/
def tiltOK (T : CombType) (p q : ℕ) (sw : Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: r, len => (!(dl? T.faces p q (T.dart d).2.2.1 (T.dart d).2.2.2 0).isNone ||
      ((Nat.beq (T.dart d).2.2.1 p && Nat.beq (T.dart d).2.2.2 q && (sw == Nat.beq len 0)) ||
       (Nat.beq (T.dart d).2.2.1 q && Nat.beq (T.dart d).2.2.2 p && (sw == !Nat.beq len 0)))) && tiltOK T p q sw r (len - 1)

/-- The conditions for the use of a rule. -/
def Rule.ok (T : CombType) : Rule → Bool
  | corner d k => Nat.blt (d / 2) T.edges.length && Nat.blt k T.faces && T.on k (T.dart d).1 && !T.on k (T.dart d).2.1
  | self i j => [i, j].all fun a => Nat.blt a T.faces
  | gpn x a b c e _ => [x, a, b, c, e].all fun a => Nat.blt a T.faces
  | gpw p q i j k l _ => [p, q, i, j, k, l].all fun a => Nat.blt a T.faces
  | gpm p q x i j k _ => [p, q, x, i, j, k].all fun a => Nat.blt a T.faces
  | met p q i j k _ => [p, q, i, j, k].all fun a => Nat.blt a T.faces
  | cyc p q ds => ([p, q].all fun a => Nat.blt a T.faces) && !ds.isEmpty && chain T (start T ds) ds (start T ds)
  | view p q ds _ sp sq => ([p, q].all fun a => Nat.blt a T.faces) && Nat.ble 3 ds.length &&
      chain T (start T ds) ds (start T ds) && decide (ds.map fun d => (T.dart d).1).Nodup &&
      ds.all fun d => sideOK p q (T.dart d).2.2.1 sp sq true && sideOK p q (T.dart d).2.2.2 sp sq false
  | dchi p q a b i c e m => ([p, q, a, b, i, c, e].all fun a => Nat.blt a T.faces) && !((dchi p q a b i c e m).clause T).isEmpty
  | dw p q a b i c e m => ([p, q, a, b, i, c, e].all fun a => Nat.blt a T.faces) && !((dw p q a b i c e m).clause T).isEmpty
  | gpuu k p q i j a b m => ([k, p, q, i, j, a, b].all fun a => Nat.blt a T.faces) && !((gpuu k p q i j a b m).clause T).isEmpty
  | gpum k p q x i j a m => ([k, p, q, x, i, j, a].all fun a => Nat.blt a T.faces) && !((gpum k p q x i j a m).clause T).isEmpty
  | cycu k p q ds => ([k, p, q].all fun a => Nat.blt a T.faces) && !((cycu k p q ds).clause T).isEmpty &&
      chain T (start T ds) ds (start T ds)
  | viewu k p q ds len sk sw => ([k, p, q].all fun a => Nat.blt a T.faces) && Nat.ble 3 ds.length &&
      chain T (start T ds) ds (start T ds) && decide (ds.map fun d => (T.dart d).1).Nodup &&
      (ds.all fun d => (!Nat.beq (T.dart d).2.2.1 k || sk) && (!Nat.beq (T.dart d).2.2.2 k || !sk) &&
        !Nat.beq (T.dart d).2.2.1 (T.dart d).2.2.2) && tiltOK T p q sw ds len

/-! ### Relations between determinants -/

theorem gp (x a b c e : ℝ³) :
    det3 x a b * det3 x c e - det3 x a c * det3 x b e + det3 x a e * det3 x b c = 0 := by
  simp only [det3_expand]; ring

theorem gp' (w a b c e : ℝ³) :
    det3 a b w * det3 c e w - det3 a c w * det3 b e w + det3 a e w * det3 b c w = 0 := by
  have := gp w a b c e
  rw [← det3_rot w a b, ← det3_rot w c e, ← det3_rot w a c, ← det3_rot w b e, ← det3_rot w a e, ← det3_rot w b c] at this
  exact this

theorem gpMixed (w x i j k : ℝ³) :
    det3 x i w * det3 x j k - det3 x j w * det3 x i k + det3 x k w * det3 x i j = 0 := by
  simp only [det3_expand]; ring

theorem gpPair (w o i c e : ℝ³) :
    det3 w o i * det3 i c e - det3 c i w * det3 e i o + det3 e i w * det3 c i o = 0 := by
  simp only [Minimality.det3_expand]; ring

theorem total_mul? {B : ℕ} {n : ℕ → ℝ³} (a b : Option ℕ) (r : List (Option ℕ × ℕ)) :
    total B n (mul? a b :: r) = ev? B n a * ev? B n b + total B n r := by
  cases a <;> cases b <;> simp [total, mul?, ev?]

theorem ev?_ng {B : ℕ} {n : ℕ → ℝ³} (a : Option ℕ) : ev? B n (a.map ng) = -ev? B n a := by
  cases a <;> simp [ev?, ev_ng]

/-! ### The edges of a solid -/

/-- The end `y` of an edge minus the end `x`, along `n f × n g`. -/
noncomputable def along (p n : ℕ → ℝ³) (d : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  ⟪cross (n d.2.2.1) (n d.2.2.2), p d.2.1 - p d.1⟫

variable {T : CombType} {p n : ℕ → ℝ³} {c : ℕ → ℝ}

theorem along_rev (x y f g : ℕ) : along p n (y, x, g, f) = along p n (x, y, f, g) := by
  simp only [along]
  rw [cross_swap, ← neg_sub, inner_neg_neg]

/-- What `edgeOK` says. -/
structure EdgeFacts (T : CombType) (e : ℕ × ℕ × ℕ × ℕ) : Prop where
  x : e.1 < T.verts
  y : e.2.1 < T.verts
  f : e.2.2.1 < T.faces
  g : e.2.2.2 < T.faces
  fx : T.on e.2.2.1 e.1 = true
  fy : T.on e.2.2.1 e.2.1 = true
  gx : T.on e.2.2.2 e.1 = true
  gy : T.on e.2.2.2 e.2.1 = true
  eq : ∀ v < T.verts, T.on e.2.2.1 v = true → T.on e.2.2.2 v = true → v = e.1 ∨ v = e.2.1
  exF : ∃ v < T.verts, T.on e.2.2.1 v = true ∧ T.on e.2.2.2 v = false
  exG : ∃ v < T.verts, T.on e.2.2.2 v = true ∧ T.on e.2.2.1 v = false
  ne : ∃ k < T.faces, T.on k e.1 ≠ T.on k e.2.1

theorem edgeFacts {e : ℕ × ℕ × ℕ × ℕ} (h : T.edgeOK e = true) : EdgeFacts T e := by
  simp only [CombType.edgeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, k, h12, h13, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun v hv a b => ?_, h10, h11, k, h12, by rw [h13, h14]; decide⟩
  rcases h9 v hv with (h | h) | h
  · rcases h with h | h
    · rw [a] at h; cases h
    · rw [b] at h; cases h
  · exact Or.inl h
  · exact Or.inr h

theorem EdgeFacts.symm {x y f g : ℕ} (h : EdgeFacts T (x, y, f, g)) : EdgeFacts T (y, x, g, f) :=
  ⟨h.y, h.x, h.g, h.f, h.gy, h.gx, h.fy, h.fx, fun v hv a b => (h.eq v hv b a).symm, h.exG, h.exF,
    h.ne.imp fun _ k => ⟨k.1, k.2.symm⟩⟩

theorem getD_getElem {α : Type} (l : List α) (a : α) {t : ℕ} (ht : t < l.length) : l.getD t a = l[t] := by
  simp [List.getD, ht]

theorem dart_cases (T : CombType) (d : ℕ) : T.dart d = T.edges.getD (d / 2) (0, 0, 0, 0) ∨
    ∃ x y f g, T.edges.getD (d / 2) (0, 0, 0, 0) = (x, y, f, g) ∧ T.dart d = (y, x, g, f) := by
  unfold CombType.dart
  cases Nat.beq (d % 2) 0
  · exact Or.inr ⟨_, _, _, _, rfl, rfl⟩
  · exact Or.inl rfl

theorem dart_facts (hT : T.ok = true) {d : ℕ} (hd : d / 2 < T.edges.length) : EdgeFacts T (T.dart d) := by
  simp only [CombType.ok, Bool.and_eq_true, List.all_eq_true] at hT
  have h := edgeFacts (hT.1 (T.edges.getD (d / 2) (0, 0, 0, 0)) (by
    rw [getD_getElem _ _ hd]; exact List.getElem_mem hd))
  rcases dart_cases T d with e | ⟨x, y, f, g, e1, e2⟩
  · rw [e]; exact h
  · rw [e2]; rw [e1] at h; exact h.symm

theorem along_dart (d : ℕ) : along p n (T.dart d) = along p n (T.edges.getD (d / 2) (0, 0, 0, 0)) := by
  rcases dart_cases T d with e | ⟨x, y, f, g, e1, e2⟩
  · rw [e]
  · rw [e1, e2, along_rev]

namespace Realizes

theorem sub_on (R : Realizes T p n c) {f v w : ℕ} (hf : f < T.faces) (hv : v < T.verts) (hw : w < T.verts)
    (h1 : T.on f v = true) (h2 : T.on f w = true) : ⟪n f, p w - p v⟫ = 0 := by
  rw [inner_sub_right, R.on f hf v hv h1, R.on f hf w hw h2, sub_self]

theorem sub_off (R : Realizes T p n c) {f v w : ℕ} (hf : f < T.faces) (hv : v < T.verts) (hw : w < T.verts)
    (h1 : T.on f v = true) (h2 : T.on f w = false) : ⟪n f, p w - p v⟫ < 0 := by
  rw [inner_sub_right, R.on f hf v hv h1]; linarith [R.off f hf w hw h2]

theorem sub_le (R : Realizes T p n c) {f v w : ℕ} (hf : f < T.faces) (hv : v < T.verts) (hw : w < T.verts)
    (h1 : T.on f v = true) : ⟪n f, p w - p v⟫ ≤ 0 := by
  cases h : T.on f w
  · exact (R.sub_off hf hv hw h1 h).le
  · exact (R.sub_on hf hv hw h1 h).le

theorem point_ne (R : Realizes T p n c) {v w k : ℕ} (hk : k < T.faces) (hv : v < T.verts) (hw : w < T.verts)
    (h : T.on k v ≠ T.on k w) : p v ≠ p w := by
  intro e
  cases h1 : T.on k v <;> cases h2 : T.on k w
  · exact h (h1.trans h2.symm)
  · have := R.off k hk v hv h1; rw [e, R.on k hk w hw h2] at this; exact lt_irrefl _ this
  · have := R.off k hk w hw h2; rw [← e, R.on k hk v hv h1] at this; exact lt_irrefl _ this
  · exact h (h1.trans h2.symm)

theorem cross_ne (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) : cross (n e.2.2.1) (n e.2.2.2) ≠ 0 := by
  intro h0
  obtain ⟨v, hv, a1, a2⟩ := h.exF
  obtain ⟨w, hw, b1, b2⟩ := h.exG
  have k := det3_cross_left (n e.2.2.1) (n e.2.2.2) (p v - p e.1) (p w - p e.1)
  rw [h0, R.sub_on h.f h.x hv h.fx a1, zero_mul, zero_sub] at k
  have h1 := mul_pos_of_neg_of_neg (R.sub_off h.g h.x hv h.gx a2) (R.sub_off h.f h.x hw h.fx b2)
  have h2 : det3 0 (p v - p e.1) (p w - p e.1) = 0 := by simp [det3_expand]
  linarith

/-- An edge is parallel to the cross product of the normals of its faces. -/
theorem dir (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) :
    ⟪cross (n e.2.2.1) (n e.2.2.2), cross (n e.2.2.1) (n e.2.2.2)⟫ • (p e.2.1 - p e.1) =
      along p n e • cross (n e.2.2.1) (n e.2.2.2) := by
  have := CubeType.cramer (n e.2.2.1) (n e.2.2.2) (cross (n e.2.2.1) (n e.2.2.2)) (p e.2.1 - p e.1)
  rw [R.sub_on h.f h.x h.y h.fx h.fy, R.sub_on h.g h.x h.y h.gx h.gy, zero_smul, zero_smul, zero_add, zero_add] at this
  exact this

theorem along_ne (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) : along p n e ≠ 0 := by
  intro h0
  have := R.dir h
  rw [h0, zero_smul] at this
  obtain ⟨k, hk, hne⟩ := h.ne
  rcases smul_eq_zero.1 this with r | r
  · exact R.cross_ne h (inner_self_eq_zero.1 r)
  · exact R.point_ne hk h.x h.y hne (sub_eq_zero.1 r).symm

theorem corner_eq (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) (k : ℝ³) :
    ⟪cross (n e.2.2.1) (n e.2.2.2), cross (n e.2.2.1) (n e.2.2.2)⟫ * ⟪k, p e.2.1 - p e.1⟫ =
      along p n e * det3 (n e.2.2.1) (n e.2.2.2) k := by
  have := congrArg (fun x => ⟪k, x⟫) (R.dir h)
  simpa only [real_inner_smul_right, inner_cross] using this

theorem along_mul_det (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) {k : ℕ} (hk : k < T.faces)
    (h1 : T.on k e.1 = true) (h2 : T.on k e.2.1 = false) : along p n e * det3 (n e.2.2.1) (n e.2.2.2) (n k) < 0 := by
  rw [← R.corner_eq h]
  exact mul_neg_of_pos_of_neg (real_inner_self_pos.2 (R.cross_ne h)) (R.sub_off hk h.x h.y h1 h2)

theorem link_pos (R : Realizes T p n c) {a b : ℕ × ℕ × ℕ × ℕ} (ha : EdgeFacts T a) (hb : EdgeFacts T b)
    (h : T.link a b = true) : 0 < along p n a * along p n b := by
  simp only [CombType.link, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have k1 := R.along_mul_det ha hb.g h3 h4
  have k2 := R.along_mul_det hb ha.f h5 h6
  rw [← h2, det3_rot] at k2
  have := mul_pos_of_neg_of_neg k1 k2
  have e : ∀ x y d : ℝ, x * d * (y * d) = (x * y) * (d * d) := fun x y d => by ring
  rw [e] at this
  exact pos_of_mul_pos_left this (mul_self_nonneg _)

/-- All edges have the same orientation. -/
theorem along_sign (R : Realizes T p n c) (hT : T.ok = true) (t : ℕ) (ht : t < T.edges.length) :
    0 < along p n (T.dart 0) * along p n (T.dart (2 * t)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      exact mul_self_pos.2 (R.along_ne (dart_facts hT (by simpa using ht)))
    have h := hT
    simp only [CombType.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
      Nat.beq_eq] at h
    obtain ⟨s, hs, hl⟩ := (h.2 t ht).resolve_left h0.ne'
    have i := ih s hs (hs.trans ht)
    have same : ∀ u a, a = 2 * u ∨ a = 2 * u + 1 → along p n (T.dart a) = along p n (T.dart (2 * u)) := by
      intro u a ha
      rw [along_dart a, along_dart (2 * u)]
      congr 2; omega
    have key : 0 < along p n (T.dart (2 * t)) * along p n (T.dart (2 * s)) := by
      simp only [CombType.linked, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hl
      have go : ∀ a b, (a = 2 * t ∨ a = 2 * t + 1) → (b = 2 * s ∨ b = 2 * s + 1) →
          T.link (T.dart a) (T.dart b) = true ∨ T.link (T.dart b) (T.dart a) = true →
          0 < along p n (T.dart (2 * t)) * along p n (T.dart (2 * s)) := by
        intro a b ha hb h
        rw [← same t a ha, ← same s b hb]
        have fa := dart_facts hT (d := a) (by omega)
        have fb := dart_facts hT (d := b) (by omega)
        rcases h with h | h
        · exact R.link_pos fa fb h
        · rw [mul_comm]; exact R.link_pos fb fa h
      rcases hl with (h | h) | (h | h)
      exacts [go _ _ (Or.inl rfl) (Or.inl rfl) h, go _ _ (Or.inl rfl) (Or.inr rfl) h,
        go _ _ (Or.inr rfl) (Or.inl rfl) h, go _ _ (Or.inr rfl) (Or.inr rfl) h]
    have := mul_pos i key
    have e : ∀ x y z : ℝ, x * y * (z * y) = (x * z) * (y * y) := fun x y z => by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (mul_self_nonneg _)

/-- The mirror image in the origin. -/
theorem neg (R : Realizes T p n c) : Realizes T (fun v => -p v) (fun f => -n f) c :=
  ⟨fun f hf v hv h => by rw [inner_neg_neg]; exact R.on f hf v hv h,
    fun f hf v hv h => by rw [inner_neg_neg]; exact R.off f hf v hv h⟩

/-- The vertices. -/
noncomputable def points (T : CombType) (p : ℕ → ℝ³) : Finset ℝ³ := (range T.verts).image p

theorem step (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) (ha : 0 < along p n e) :
    Minimality.CubeType.Step (points T p) (n e.2.2.1) (n e.2.2.2) (p e.1) (p e.2.1) := by
  have hc := real_inner_self_pos.2 (R.cross_ne h)
  refine ⟨mem_image_of_mem _ (mem_range.2 h.x), mem_image_of_mem _ (mem_range.2 h.y),
    ⟨_, mul_pos (inv_pos.2 hc) ha, ?_⟩, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [mul_smul, ← R.dir h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  all_goals obtain ⟨v, hv, rfl⟩ := mem_image.1 hz; rw [mem_range] at hv
  · exact R.sub_le h.f h.x hv h.fx
  · exact R.sub_le h.g h.x hv h.gx
  · intro a b
    have on : ∀ f < T.faces, T.on f e.1 = true → ⟪n f, p v - p e.1⟫ = 0 → T.on f v = true := by
      intro f hf h1 h2
      cases h3 : T.on f v
      · exact absurd h2 (R.sub_off hf h.x hv h1 h3).ne
      · rfl
    exact (h.eq v hv (on _ h.f h.fx a) (on _ h.g h.gx b)).imp (congrArg p) (congrArg p)

/-- The edge rises along `u` with the sign of `det (n f, n g, u)`. -/
theorem rise (R : Realizes T p n c) {e : ℕ × ℕ × ℕ × ℕ} (h : EdgeFacts T e) (ha : 0 < along p n e) (u : ℝ³) :
    ∃ l : ℝ, 0 < l ∧ ⟪p e.2.1 - p e.1, u⟫ = l * det3 (n e.2.2.1) (n e.2.2.2) u := by
  obtain ⟨l, hl, e⟩ := (R.step h ha).dir
  exact ⟨l, hl, by rw [e, real_inner_smul_left]; rfl⟩

end Realizes

/-! ### The clauses hold -/

theorem beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by simpa [Nat.blt] using h

/-- Around a path that never descends and rises somewhere, the end is higher than the start. -/
theorem chain_rises (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    (u : ℝ³) (ds : List ℕ) (a b : ℕ) (hc : chain T a ds b = true)
    (h : ∀ d ∈ ds, 0 ≤ det3 (n (T.dart d).2.2.1) (n (T.dart d).2.2.2) u) :
    ⟪p a, u⟫ ≤ ⟪p b, u⟫ ∧ ((∃ d ∈ ds, 0 < det3 (n (T.dart d).2.2.1) (n (T.dart d).2.2.2) u) → ⟪p a, u⟫ < ⟪p b, u⟫) := by
  induction ds generalizing a with
  | nil =>
    simp only [chain, Nat.beq_eq] at hc
    simp [hc]
  | cons d r ih =>
    simp only [chain, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1 := lt_of_blt h1
    obtain ⟨l, hl, e⟩ := R.rise (dart_facts hT h1) (hor d h1) u
    have k := mul_nonneg hl.le (h d List.mem_cons_self)
    rw [← e, inner_sub_left, h2] at k
    have := ih _ h3 fun d hd => h d (List.mem_cons_of_mem _ hd)
    refine ⟨by linarith [this.1], ?_⟩
    rintro ⟨d', hd', hp⟩
    rcases List.mem_cons.1 hd' with rfl | hd'
    · have k := mul_pos hl hp
      rw [← e, inner_sub_left, h2] at k
      linarith [this.1]
    · linarith [this.2 ⟨d', hd', hp⟩]

theorem heights_get (T : CombType) (lit : ℕ → ℕ → Option ℕ) (ds : List ℕ) (len t : ℕ) (ht : t < ds.length) {a : ℕ}
    (ha : lit (T.dart (ds.getD t 0)).2.2.1 (T.dart (ds.getD t 0)).2.2.2 = some a) :
    (bif Nat.beq (len - t) 0 then ng a else a) ∈ heights T lit ds len := by
  induction ds generalizing len t with
  | nil => simp at ht
  | cons d r ih =>
    unfold heights
    cases t with
    | zero =>
      rw [List.getD_cons_zero] at ha
      rw [ha]; exact List.mem_cons_self
    | succ t =>
      have := ih (len - 1) t (by simpa using ht) (by simpa using ha)
      rw [show len - 1 - t = len - (t + 1) by omega] at this
      cases lit (T.dart d).2.2.1 (T.dart d).2.2.2
      · exact this
      · exact List.mem_cons_of_mem _ this

theorem tiltOK_get (T : CombType) (p q : ℕ) (sw : Bool) (ds : List ℕ) (len t : ℕ) (h : tiltOK T p q sw ds len = true)
    (ht : t < ds.length) (h0 : dl? T.faces p q (T.dart (ds.getD t 0)).2.2.1 (T.dart (ds.getD t 0)).2.2.2 0 = none) :
    ((T.dart (ds.getD t 0)).2.2.1 = p ∧ (T.dart (ds.getD t 0)).2.2.2 = q ∧ sw = Nat.beq (len - t) 0) ∨
    ((T.dart (ds.getD t 0)).2.2.1 = q ∧ (T.dart (ds.getD t 0)).2.2.2 = p ∧ sw = !Nat.beq (len - t) 0) := by
  induction ds generalizing len t with
  | nil => simp at ht
  | cons d r ih =>
    rw [tiltOK, Bool.and_eq_true] at h
    cases t with
    | zero =>
      rw [List.getD_cons_zero] at h0 ⊢
      have h1 := h.1
      rw [h0] at h1
      simp only [Option.isNone_none, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h1
      simpa only [Nat.sub_zero, and_assoc] using h1
    | succ t =>
      have := ih (len - 1) t h.2 (by simpa using ht) (by simpa using h0)
      rw [show len - 1 - t = len - (t + 1) by omega] at this
      simpa using this

theorem dl?_none {B i j k l : ℕ} (m m' : ℕ) (h : dl? B i j k l m = none) : dl? B i j k l m' = none := by
  unfold dl? at h ⊢
  cases h1 : Nat.beq (spair B i j).1 (spair B k l).1
  · rw [h1] at h; simp at h
  · rfl

/-- The steps of a closed path. -/
theorem chain_get (T : CombType) (ds : List ℕ) (a b : ℕ) (hc : chain T a ds b = true) :
    ∀ t < ds.length, ds.getD t 0 / 2 < T.edges.length ∧ (T.dart (ds.getD t 0)).2.1 =
      if t + 1 < ds.length then (T.dart (ds.getD (t + 1) 0)).1 else b := by
  induction ds generalizing a with
  | nil => simp
  | cons d r ih =>
    simp only [chain, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    intro t ht
    cases t with
    | zero =>
      refine ⟨lt_of_blt h1, ?_⟩
      cases r with
      | nil => simpa [chain] using h3
      | cons d' r =>
        simp only [chain, Bool.and_eq_true, Nat.beq_eq] at h3
        simp [h3.1.2]
    | succ t =>
      have := ih _ h3 t (by simpa using ht)
      simpa using this

theorem sideLit_lex {B p q f : ℕ} {n : ℕ → ℝ³} {sp sq : Bool} (hp : p < B) (hq : q < B) (hf : f < B) (s : Bool) {v : ℝ³}
    (hpv : ⟪n p, v⟫ = if sp then 1 else -1) (hqv : ⟪n q, v⟫ = if sq then 1 else -1)
    (hok : sideOK p q f sp sq s = true) (hl : ∀ l ∈ sideLit B p q f s, ev B n l < 0) :
    Lex (if s then ⟪n f, cross (n p) (n q)⟫ else -⟪n f, cross (n p) (n q)⟫) (if s then ⟪n f, v⟫ else -⟪n f, v⟫) := by
  simp only [sideOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  by_cases h1 : f = p
  · subst h1
    have : sp = s := hok.1.resolve_left (by simp)
    subst this
    refine Or.inr ⟨by rw [inner_cross, CubeType.det3_self_left]; simp, ?_⟩
    rw [hpv]; cases sp <;> simp
  by_cases h2 : f = q
  · subst h2
    have : sq = s := hok.2.resolve_left (by simp)
    subst this
    refine Or.inr ⟨by rw [inner_cross, CubeType.det3_self_right]; simp, ?_⟩
    rw [hqv]; cases sq <;> simp
  have e1 := beq_ne h1
  have e2 := beq_ne h2
  left
  unfold sideLit at hl
  rw [e1, e2, Bool.or_false, Bool.cond_false] at hl
  have := hl _ List.mem_cons_self
  rw [inner_cross]
  cases s <;> simp only [Bool.cond_true, Bool.cond_false, ev_ng, ev_tl hp hq hf] at this <;> simpa using this

/-- A rim that first descends and then ascends gives an inward motion, at the view `u` tilted toward `v`. -/
theorem rim_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {ds : List ℕ} {len : ℕ} {u v : ℝ³} (hu0 : u ≠ 0) (h3 : 3 ≤ ds.length) (hc : chain T (start T ds) ds (start T ds) = true)
    (hnd : (ds.map fun d => (T.dart d).1).Nodup)
    (hside : ∀ d ∈ ds, Lex ⟪n (T.dart d).2.2.1, u⟫ ⟪n (T.dart d).2.2.1, v⟫ ∧
      Lex (-⟪n (T.dart d).2.2.2, u⟫) (-⟪n (T.dart d).2.2.2, v⟫))
    (hdn : ∀ t < ds.length, t < len → Lex (-det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u)
      (-det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v))
    (hup : ∀ t < ds.length, len ≤ t → Lex (det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u)
      (det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v)) :
    HasInwardMotion (Realizes.points T p) := by
  have get := chain_get T ds _ _ hc
  have mem : ∀ t < ds.length, ds.getD t 0 ∈ ds := fun t ht => by
    rw [getD_getElem _ _ ht]; exact List.getElem_mem ht
  have facts : ∀ t < ds.length, EdgeFacts T (T.dart (ds.getD t 0)) := fun t ht => dart_facts hT (get t ht).1
  have sc : ∀ {l x y : ℝ}, 0 < l → Lex x y → Lex (l * x) (l * y) := fun hl h =>
    h.imp (mul_pos hl) fun h => ⟨by rw [h.1, mul_zero], mul_pos hl h.2⟩
  have rs : ∀ t < ds.length, ∃ l : ℝ, 0 < l ∧ ∀ x, ⟪p (T.dart (ds.getD t 0)).2.1 - p (T.dart (ds.getD t 0)).1, x⟫ =
      l * det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) x := fun t ht => by
    obtain ⟨l, hl, e⟩ := (R.step (facts t ht) (hor _ (get t ht).1)).dir
    exact ⟨l, hl, fun x => by rw [e, real_inner_smul_left]; rfl⟩
  have dn : ∀ t < ds.length, t < len → Lex (-⟪p (T.dart (ds.getD t 0)).2.1 - p (T.dart (ds.getD t 0)).1, u⟫)
      (-⟪p (T.dart (ds.getD t 0)).2.1 - p (T.dart (ds.getD t 0)).1, v⟫) := fun t ht hl => by
    obtain ⟨l, h0, e⟩ := rs t ht
    rw [e, e, ← mul_neg, ← mul_neg]; exact sc h0 (hdn t ht hl)
  have up : ∀ t < ds.length, len ≤ t → Lex ⟪p (T.dart (ds.getD t 0)).2.1 - p (T.dart (ds.getD t 0)).1, u⟫
      ⟪p (T.dart (ds.getD t 0)).2.1 - p (T.dart (ds.getD t 0)).1, v⟫ := fun t ht hl => by
    obtain ⟨l, h0, e⟩ := rs t ht
    rw [e, e]; exact sc h0 (hup t ht hl)
  have rim : ∀ t < ds.length, RimStep (Realizes.points T p) u v (n (T.dart (ds.getD t 0)).2.2.1)
      (n (T.dart (ds.getD t 0)).2.2.2) (p (T.dart (ds.getD t 0)).1) (p (T.dart (ds.getD t 0)).2.1) := fun t ht =>
    ⟨R.step (facts t ht) (hor _ (get t ht).1), (hside _ (mem t ht)).1, (hside _ (mem t ht)).2⟩
  have : NeZero ds.length := ⟨by omega⟩
  have : Fact (1 < ds.length) := ⟨by omega⟩
  let r : ZMod ds.length → ℝ³ := fun a => p (T.dart (ds.getD a.val 0)).1
  have next : ∀ a : ZMod ds.length, p (T.dart (ds.getD a.val 0)).2.1 = r (a + 1) := by
    intro a
    have ha := ZMod.val_lt a
    change _ = p (T.dart (ds.getD (a + 1).val 0)).1
    rw [(get _ ha).2, ZMod.val_add, ZMod.val_one]
    split_ifs with q
    · rw [Nat.mod_eq_of_lt q]
    · rw [show a.val + 1 = ds.length by omega, Nat.mod_self]; rfl
  have pne : ∀ a b : ZMod ds.length, a ≠ b → r a ≠ r b := by
    intro a b hab he
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have hv : (T.dart (ds.getD a.val 0)).1 ≠ (T.dart (ds.getD b.val 0)).1 := by
      intro e
      apply hab
      apply ZMod.val_injective
      rw [getD_getElem _ _ ha, getD_getElem _ _ hb] at e
      exact (hnd.getElem_inj_iff (hi := by simpa using ha) (hj := by simpa using hb)).1 (by simpa using e)
    -- a point on both faces at `a` is one of the ends
    have Fa := facts _ ha
    have Fb := facts _ hb
    have S := rim _ ha
    have on : ∀ f < T.faces, T.on f (T.dart (ds.getD a.val 0)).1 = true → T.on f (T.dart (ds.getD b.val 0)).1 = true := by
      intro f hf h1
      by_contra h2
      exact R.point_ne hf Fa.x Fb.x (by rw [h1]; exact fun h => h2 h.symm) he
    rcases Fa.eq _ Fb.x (on _ Fa.f Fa.fx) (on _ Fa.g Fa.gx) with q | q
    · exact hv q.symm
    · obtain ⟨k, hk, hne⟩ := Fa.ne
      exact R.point_ne hk Fa.x Fa.y hne (by rw [← q]; exact he)
  refine hasInwardMotion_of_lexView _ u v 0 hu0 h3 r (fun a => mem_image_of_mem _ (mem_range.2 (facts _ (ZMod.val_lt a)).x))
    (fun a b h1 h2 => ?_) (fun y hy h1 a => ?_) ⟨0, fun a ha => ?_⟩
  · have S := rim _ (ZMod.val_lt a)
    rw [next] at S
    exact S.lexPos (mem_image_of_mem _ (mem_range.2 (facts _ (ZMod.val_lt b)).x)) (pne b a h1) (pne b (a + 1) h2) 0
  · have S := rim _ (ZMod.val_lt a)
    rw [next] at S
    exact S.lexPos hy (h1 a) (h1 (a + 1)) 0
  · have lx : ∀ {x y : ℝ}, Lex x y → MinimalityExtra.LexView.LexPos3 x y 0 := fun h => h.imp id fun h => ⟨h.1, Or.inl h.2⟩
    rcases le_or_gt len a.val with q | q
    · right
      have := up _ (ZMod.val_lt a) q
      rw [next] at this
      rw [inner_zero_right]; exact lx this
    · left
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by ring⟩
      have hb := ZMod.val_lt b
      have hb1 : b.val + 1 < ds.length := by
        by_contra hge
        apply ha
        apply ZMod.val_injective
        rw [ZMod.val_add, ZMod.val_one, show b.val + 1 = ds.length by omega, Nat.mod_self, ZMod.val_zero]
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hb1] at q
      have := dn _ hb (by omega)
      rw [next] at this
      rw [add_sub_cancel_right, ← neg_sub, inner_neg_left, inner_neg_left, inner_zero_right]; exact lx this

/-- A view next to `n i × n j`. -/
theorem view_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {i j : ℕ} {ds : List ℕ} {len : ℕ} {si sj : Bool} (hok : (Rule.view i j ds len si sj).ok T = true)
    (h : ∀ l ∈ (Rule.view i j ds len si sj).clause T, ev T.faces n l < 0) : HasInwardMotion (Realizes.points T p) := by
  simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, hc⟩, hnd⟩, hside⟩ := hok
  have hi := lt_of_blt hi
  have hj := lt_of_blt hj
  have h3 := Nat.le_of_ble_eq_true h3
  have get := chain_get T ds _ _ hc
  simp only [Rule.clause, List.mem_append, List.mem_flatMap] at h
  set u := cross (n i) (n j) with hu
  have facts : ∀ t < ds.length, EdgeFacts T (T.dart (ds.getD t 0)) := fun t ht => dart_facts hT (get t ht).1
  have dn : ∀ t < ds.length, t < len → det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u < 0 := by
    intro t ht hl
    have := h _ (Or.inr (heights_get T _ ds len t ht rfl))
    rwa [beq_ne (by omega), Bool.cond_false, ev_ql' hi hj (facts t ht).f (facts t ht).g] at this
  have up : ∀ t < ds.length, len ≤ t → 0 < det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u := by
    intro t ht hl
    have := h _ (Or.inr (heights_get T _ ds len t ht rfl))
    rw [show len - t = 0 by omega, Nat.beq_refl, Bool.cond_true, ev_ng, ev_ql' hi hj (facts t ht).f (facts t ht).g] at this
    exact neg_neg_iff_pos.1 this
  have hu0 : u ≠ 0 := by
    intro h0
    have z : ∀ x y : ℝ³, det3 x y 0 = 0 := fun x y => inner_zero_right _
    rcases lt_or_ge 0 len with q | q
    · have := dn 0 (by omega) q; rw [h0, z] at this; exact lt_irrefl _ this
    · have := up 0 (by omega) q; rw [h0, z] at this; exact lt_irrefl _ this
  obtain ⟨v, hv1, hv2⟩ := MinimalityExtra.PlaneView.exists_inner_eq (a := n i) (b := n j) (n := u) (real_inner_self_pos.2 hu0).ne'
    (if si then 1 else -1) (if sj then 1 else -1)
  refine rim_sound (v := v) R hT hor hu0 h3 hc hnd (fun d hd => ?_) (fun t ht hl => Or.inl (neg_pos.2 (dn t ht hl)))
    fun t ht hl => Or.inl (up t ht hl)
  have s := hside d hd
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
  have F := facts t ht
  rw [getD_getElem _ _ ht] at F
  constructor
  · simpa using sideLit_lex hi hj F.f true hv1 hv2 s.1 fun l hl => h l (Or.inl ⟨_, hd, Or.inl hl⟩)
  · simpa using sideLit_lex hi hj F.g false hv1 hv2 s.2 fun l hl => h l (Or.inl ⟨_, hd, Or.inr hl⟩)

/-- A view next to `n k × (n i × n j)`, tilted. -/
theorem viewu_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {k i j : ℕ} {ds : List ℕ} {len : ℕ} {sk sw : Bool} (hok : (Rule.viewu k i j ds len sk sw).ok T = true)
    (h : ∀ l ∈ (Rule.viewu k i j ds len sk sw).clause T, ev T.faces n l < 0) : HasInwardMotion (Realizes.points T p) := by
  simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨hk, hi, hj⟩, h3⟩, hc⟩, hnd⟩, hside⟩, htilt⟩ := hok
  have hk := lt_of_blt hk
  have hi := lt_of_blt hi
  have hj := lt_of_blt hj
  have h3 := Nat.le_of_ble_eq_true h3
  have get := chain_get T ds _ _ hc
  simp only [Rule.clause, List.mem_append, List.mem_flatMap] at h
  set w := cross (n i) (n j) with hw
  set u := cross (n k) w with hu
  have facts : ∀ d ∈ ds, EdgeFacts T (T.dart d) := fun d hd => by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
    have := (get t ht).1
    rw [getD_getElem _ _ ht] at this
    exact dart_facts hT this
  have mem : ∀ t < ds.length, ds.getD t 0 ∈ ds := fun t ht => by
    rw [getD_getElem _ _ ht]; exact List.getElem_mem ht
  have fu : ∀ f, det3 (n f) (n k) w = ⟪n f, u⟫ := fun f => by
    rw [hu, inner_cross]; exact (det3_rot _ _ _).symm
  have vis : ∀ d ∈ ds, (T.dart d).2.2.1 ≠ k → 0 < ⟪n (T.dart d).2.2.1, u⟫ := by
    intro d hd hne
    have := h _ (Or.inl ⟨d, hd, Or.inl (by unfold sideLitU; rw [beq_ne hne]; exact List.mem_cons_self)⟩)
    rw [Bool.cond_true, ev_ng, ev_ql' hi hj (facts d hd).f hk, fu] at this
    exact neg_neg_iff_pos.1 this
  have hid : ∀ d ∈ ds, (T.dart d).2.2.2 ≠ k → ⟪n (T.dart d).2.2.2, u⟫ < 0 := by
    intro d hd hne
    have := h _ (Or.inl ⟨d, hd, Or.inr (by unfold sideLitU; rw [beq_ne hne]; exact List.mem_cons_self)⟩)
    rwa [Bool.cond_false, ev_ql' hi hj (facts d hd).g hk, fu] at this
  have hu0 : u ≠ 0 := by
    intro h0
    have hd := mem 0 (by omega)
    by_cases e : (T.dart (ds.getD 0 0)).2.2.1 = k
    · have := hid _ hd fun e' => by
        have := (hside _ hd).2
        rw [e, e', Nat.beq_refl] at this; cases this
      rw [h0, inner_zero_right] at this; exact lt_irrefl _ this
    · have := vis _ hd e
      rw [h0, inner_zero_right] at this; exact lt_irrefl _ this
  obtain ⟨v, hv1, hv2⟩ := MinimalityExtra.PlaneView.exists_inner_eq (a := n k) (b := w) (n := u) (real_inner_self_pos.2 hu0).ne'
    (if sk then 1 else -1) (if sw then 1 else -1)
  have ku : ⟪n k, u⟫ = 0 := by rw [hu, inner_cross, CubeType.det3_self_left]
  -- the height of an edge of the rim
  have hgt : ∀ t < ds.length, Lex
      (bif Nat.beq (len - t) 0 then det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u
        else -det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) u)
      (bif Nat.beq (len - t) 0 then det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v
        else -det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v) := by
    intro t ht
    have F := facts _ (mem t ht)
    have E := ev_du (n := n) hi hj hk F.f F.g
    cases hl : dl? T.faces i j (T.dart (ds.getD t 0)).2.2.1 (T.dart (ds.getD t 0)).2.2.2 k with
    | some a =>
      have := h _ (Or.inr (heights_get T _ ds len t ht hl))
      rw [hl, ev?_some] at E
      left
      rw [← E]
      cases hb : Nat.beq (len - t) 0 <;> rw [hb] at this <;> simp only [Bool.cond_true, Bool.cond_false, ev_ng] at this ⊢ <;>
        linarith
    | none =>
      rw [hl] at E
      change 0 = _ at E
      right
      rw [← E]
      refine ⟨by cases Nat.beq (len - t) 0 <;> simp, ?_⟩
      rcases tiltOK_get T i j sw ds len t htilt ht (dl?_none k 0 hl) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · have e : det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v = ⟪w, v⟫ := by rw [e1, e2]; rfl
        rw [e, hv2, e3]
        cases Nat.beq (len - t) 0 <;> simp
      · have e : det3 (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2) v = -⟪w, v⟫ := by
          rw [e1, e2, det3_swap₁₂]; rfl
        rw [e, hv2, e3]
        cases Nat.beq (len - t) 0 <;> simp
  refine rim_sound (v := v) (len := len) R hT hor hu0 h3 hc hnd (fun d hd => ⟨?_, ?_⟩) (fun t ht hl => ?_) fun t ht hl => ?_
  · by_cases e : (T.dart d).2.2.1 = k
    · have : sk = true := (hside d hd).1.1.resolve_left (by rw [e, Nat.beq_refl]; simp)
      right; rw [e, ku, hv1, this]; simp
    · exact Or.inl (vis d hd e)
  · by_cases e : (T.dart d).2.2.2 = k
    · have : sk = false := (hside d hd).1.2.resolve_left (by rw [e, Nat.beq_refl]; simp)
      right; rw [e, ku, hv1, this]; simp
    · exact Or.inl (neg_pos.2 (hid d hd e))
  · have := hgt t ht
    rwa [beq_ne (by omega)] at this
  · have := hgt t ht
    rwa [show len - t = 0 by omega] at this

theorem ev_tl? {B i j k : ℕ} {n : ℕ → ℝ³} (hi : i < B) (hj : j < B) (hk : k < B) :
    ev? B n (tl? B i j k) = det3 (n i) (n j) (n k) := by
  unfold tl?
  by_cases h1 : k = i
  · subst h1; simp only [Nat.beq_refl, Bool.true_or, Bool.cond_true, ev?, CubeType.det3_self_left]
  by_cases h2 : k = j
  · subst h2; simp only [Nat.beq_refl, Bool.or_true, Bool.cond_true, ev?, CubeType.det3_self_right]
  have e1 := beq_ne h1
  have e2 := beq_ne h2
  rw [e1, e2]
  exact ev_tl hi hj hk

theorem rel_false {B : ℕ} {n : ℕ → ℝ³} {want : Bool} {r : List (Option ℕ × ℕ)} {m : ℕ} (hr : total B n r = 0)
    (hne : relClause want r m ≠ []) (h : ∀ l ∈ relClause want r m, ev B n l < 0) : False := by
  have := (relClause_sound want r m h).2 hne
  rw [hr] at this
  cases want <;> simp at this

theorem relClause_ne (want : Bool) (a b m : ℕ) (r : List (Option ℕ × ℕ)) : relClause want ((some a, b) :: r) m ≠ [] := by
  unfold relClause; cases Nat.beq (m % 2) 1 <;> simp

/-- If all literals of a clause fail, the solid has an inward motion. -/
theorem rule_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    (r : Rule) (hok : r.ok T = true) (h : ∀ l ∈ r.clause T, ev T.faces n l < 0) : HasInwardMotion (Realizes.points T p) := by
  cases r with
  | view i j ds len si sj => exact view_sound R hT hor hok h
  | viewu k i j ds len sk sw => exact viewu_sound R hT hor hok h
  | dchi p q a b i c e m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := hok
    refine rel_false ?_ hne h
    simp only [total_mul?]
    simp only [total, ev?_some, ev_ng, ev_ql', ev_tl, ev_dl?, lt_of_blt, h1, h2, h3, h4, h5, h6, h7]
    linear_combination gpPair (cross (n p) (n q)) (cross (n a) (n b)) (n i) (n c) (n e)
  | dw p q a b i c e m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := hok
    refine rel_false ?_ hne h
    simp only [total_mul?]
    simp only [total, ev?_some, ev?_ng, ev_ql', ev_dl?, lt_of_blt, h1, h2, h3, h4, h5, h6, h7]
    have := gp (cross (n p) (n q)) (cross (n a) (n b)) (n i) (n c) (n e)
    rw [← det3_rot _ (n c) (n e), ← det3_rot _ (n i) (n e), ← det3_rot _ (n i) (n c)] at this
    linear_combination this
  | gpuu k p q i j a b m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := hok
    refine rel_false ?_ hne h
    simp only [total_mul?]
    simp only [total, ev?_ng, ev_du, lt_of_blt, h1, h2, h3, h4, h5, h6, h7]
    linear_combination gp' (cross (n k) (cross (n p) (n q))) (n i) (n j) (n a) (n b)
  | gpum k p q x i j a m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hne⟩ := hok
    refine rel_false ?_ hne h
    simp only [total_mul?]
    simp only [total, ev?_some, ev?_ng, ev_du, ev_tl, lt_of_blt, h1, h2, h3, h4, h5, h6, h7]
    linear_combination gpMixed (cross (n k) (cross (n p) (n q))) (n x) (n i) (n j) (n a)
  | cycu k i j ds =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨⟨h1, h2, h3⟩, hne⟩, h4⟩ := hok
    have key : ∀ d ∈ ds, ∀ a, dl? T.faces i j (T.dart d).2.2.1 (T.dart d).2.2.2 k = some a →
        0 < det3 (n (T.dart d).2.2.1) (n (T.dart d).2.2.2) (cross (n k) (cross (n i) (n j))) := by
      intro d hd a ha
      have := h (ng a) (List.mem_filterMap.2 ⟨d, hd, by rw [ha]; rfl⟩)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
      have hd2 := (chain_get T ds _ _ h4 t ht).1
      rw [getD_getElem _ _ ht] at hd2
      have F := dart_facts hT hd2
      rw [← ev_du (lt_of_blt h2) (lt_of_blt h3) (lt_of_blt h1) F.f F.g, ha, ev?_some]
      rw [ev_ng] at this
      linarith
    refine lt_irrefl _ ((chain_rises R hT hor (cross (n k) (cross (n i) (n j))) ds _ _ h4 fun d hd => ?_).2 ?_)
    · cases ha : dl? T.faces i j (T.dart d).2.2.1 (T.dart d).2.2.2 k with
      | some a => exact (key d hd a ha).le
      | none =>
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
        have hd2 := (chain_get T ds _ _ h4 t ht).1
        rw [getD_getElem _ _ ht] at hd2
        have F := dart_facts hT hd2
        rw [← ev_du (lt_of_blt h2) (lt_of_blt h3) (lt_of_blt h1) F.f F.g, ha]; exact le_rfl
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 hl
      obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 e
      exact ⟨d, hd, key d hd a ha⟩
  | corner d k =>
    exfalso
    simp only [Rule.ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    have h1 := lt_of_blt h1
    have h2 := lt_of_blt h2
    have F := dart_facts hT h1
    have := h _ List.mem_cons_self
    rw [ev_ng, ev_tl F.f F.g h2] at this
    have k := R.along_mul_det F h2 h3 h4
    exact absurd (mul_pos (hor d h1) (by linarith)) k.not_gt
  | self i j =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    have := h _ List.mem_cons_self
    rw [ev_ql (lt_of_blt hok.1) (lt_of_blt hok.2) (lt_of_blt hok.1) (lt_of_blt hok.2)] at this
    exact absurd real_inner_self_nonneg this.not_ge
  | gpn x a b c e m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok
    refine rel_false ?_ (relClause_ne _ _ _ _ _) h
    simp only [total, ev?, ev_ng, ev_tl, lt_of_blt, h1, h2, h3, h4, h5]
    linear_combination gp (n x) (n a) (n b) (n c) (n e)
  | gpw p q i j k l m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    refine rel_false ?_ (relClause_ne _ _ _ _ _) h
    simp only [total, ev?, ev_ng, ev_ql', lt_of_blt, h1, h2, h3, h4, h5, h6]
    linear_combination gp' (cross (n p) (n q)) (n i) (n j) (n k) (n l)
  | gpm p q x i j k m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    refine rel_false ?_ (relClause_ne _ _ _ _ _) h
    simp only [total, ev?, ev_ng, ev_ql', ev_tl, lt_of_blt, h1, h2, h3, h4, h5, h6]
    linear_combination gpMixed (cross (n p) (n q)) (n x) (n i) (n j) (n k)
  | met p q i j k m =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok
    refine rel_false ?_ (relClause_ne _ _ _ _ _) h
    simp only [total, ev?_some, ev_ng, ev_ql', ev_tl, ev_tl?, lt_of_blt, h1, h2, h3, h4, h5]
    have := norm_view (n i) (n j) (n k) (cross (n p) (n q))
    simp only [inner_cross, det3_swap₁₂ (n i) (n k)] at this
    linear_combination -this
  | cyc p' q ds =>
    exfalso
    simp only [Rule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    have h1 := lt_of_blt h1
    have h2 := lt_of_blt h2
    have key : ∀ d ∈ ds, 0 < det3 (n (T.dart d).2.2.1) (n (T.dart d).2.2.2) (cross (n p') (n q)) := by
      intro d hd
      have := h _ (List.mem_map_of_mem hd)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
      have hd2 := (chain_get T ds _ _ h4 t ht).1
      rw [getD_getElem _ _ ht] at hd2
      have F := dart_facts hT hd2
      rw [ev_ng, ev_ql' h1 h2 F.f F.g] at this
      linarith
    refine lt_irrefl _ ((chain_rises R hT hor (cross (n p') (n q)) ds _ _ h4 fun d hd => (key d hd).le).2 ?_)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds (by rintro rfl; simp at h3)
    exact ⟨d, hd, key d hd⟩

/-- The signs that occur in a certificate. -/
def vars (T : CombType) (rules : List Rule) : List ℕ := rules.flatMap fun r => (r.clause T).map (· / 2)

theorem val_neg (B v : ℕ) : val B (fun f => -n f) v ≠ 0 ↔ val B n v ≠ 0 := by
  have e : ∀ a, pcross B (fun f => -n f) a = pcross B n a := fun a => by
    unfold pcross; ext i; fin_cases i <;> simp [cross]
  unfold val
  split_ifs
  · rw [det3_neg_neg, det3_neg₃, neg_ne_zero]
  · rw [e, e]
  · rw [e, e, det3_neg₃, neg_ne_zero]

/-- **A certificate for a combinatorial type.** If some of the clauses contradict each other, then a solid of the type is locally
Rupert, if none of the determinants and products that occur in these clauses is zero. -/
theorem isLocallyRupert_of_cert (R : Realizes T p n c) (hT : T.ok = true) (rules : List Rule)
    (hok : (rules.all (Rule.ok T)) = true) (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (Rule.clause T), SatCl ρ cl)
    (hne : ∀ v ∈ vars T rules, val T.faces n v ≠ 0) : IsLocallyRupert (Realizes.points T p) := by
  have main : ∀ (p n : ℕ → ℝ³), Realizes T p n c → (∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d)) →
      (∀ v ∈ vars T rules, val T.faces n v ≠ 0) → IsLocallyRupert (Realizes.points T p) := by
    intro p n R hor hne
    have h := hun (signs T.faces n)
    push Not at h
    obtain ⟨cl, hcl, hs⟩ := h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcl
    refine (rule_sound R hT hor r (List.all_eq_true.1 hok r hr) fun l hl => ?_).isLocallyRupert
    refine ev_neg_of_not_sat (fun hl' => hs ⟨l, hl, hl'⟩) (hne _ ?_)
    exact List.mem_flatMap.2 ⟨r, hr, List.mem_map_of_mem hl⟩
  have sgn : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart 0) * along p n (T.dart d) := by
    intro d hd
    have := R.along_sign hT _ hd
    rwa [along_dart (2 * (d / 2)), Nat.mul_div_cancel_left _ two_pos, ← along_dart d] at this
  rcases lt_or_ge 0 (along p n (T.dart 0)) with h0 | h0
  · exact main p n R (fun d hd => pos_of_mul_pos_right (sgn d hd) h0.le) hne
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    have e : (Realizes.points T p).image Neg.neg = Realizes.points T fun v => -p v := by
      rw [Realizes.points, image_image]; rfl
    rw [e]
    refine main _ _ R.neg (fun d hd => ?_) fun v hv => (val_neg _ v).2 (hne v hv)
    have e : ∀ x : ℕ × ℕ × ℕ × ℕ, along (fun v => -p v) (fun f => -n f) x = -along p n x := fun x => by
      simp only [along, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e]
    have := sgn d hd
    by_contra hc
    exact absurd (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)) this.not_ge

/-! ### The statement with planes -/

/-- The variable `v` stands for a number that is not zero in general position, or in very general position if `two = true`. -/
def genericVar (two : Bool) (B v : ℕ) : Bool :=
  bif Nat.blt v (B * B * B) then
    Nat.blt (v / B / B) B && !Nat.beq (v / B / B) (v / B % B) && !Nat.beq (v / B / B) (v % B) && !Nat.beq (v / B % B) (v % B)
  else bif Nat.blt v (B * B * B + B * B * (B * B)) then
    pairOK B ((v - B * B * B) / (B * B)) && pairOK B ((v - B * B * B) % (B * B))
  else two && pairOK B ((v - (B * B * B + B * B * (B * B))) / B / (B * B)) &&
    pairOK B ((v - (B * B * B + B * B * (B * B))) / B % (B * B)) &&
    !Nat.beq ((v - (B * B * B + B * B * (B * B))) / B / (B * B)) ((v - (B * B * B + B * B * (B * B))) / B % (B * B))

/-- The check of a certificate, apart from the unsatisfiability. -/
def certOK (two : Bool) (T : CombType) (rules : List Rule) : Bool :=
  rules.all fun r => r.ok T && (r.clause T).all fun l => genericVar two T.faces (l / 2)

/-- The type `T` has the faces `I`. -/
def CombType.hasFaces (T : CombType) {F V : ℕ} (I : Fin F → Finset (Fin V)) : Prop :=
  T.faces = F ∧ T.verts = V ∧ ∀ f v, T.on f.val v.val = decide (v ∈ I f)

instance (T : CombType) {F V : ℕ} (I : Fin F → Finset (Fin V)) : Decidable (T.hasFaces I) := by
  unfold CombType.hasFaces; infer_instance

theorem val_ne {two : Bool} {B : ℕ} (h3 : 3 ≤ B) {n : ℕ → ℝ³}
    (h1 : ∀ i j k, i < B → j < B → k < B → i ≠ j → i ≠ k → j ≠ k → det3 (n i) (n j) (n k) ≠ 0)
    (h2 : ∀ i j k l, i < B → j < B → k < B → l < B → i < j → k < l → (i, j) ≠ (k, l) →
      ⟪cross (n i) (n j), cross (n k) (n l)⟫ ≠ 0)
    (h4 : two = true → ∀ i j k l m, i < B → j < B → k < B → l < B → m < B → i < j → k < l → (i, j) ≠ (k, l) →
      det3 (cross (n i) (n j)) (cross (n k) (n l)) (n m) ≠ 0) {v : ℕ} (hv : genericVar two B v = true) : val B n v ≠ 0 := by
  have h0 : 0 < B := by omega
  have blt : ∀ {a b : ℕ}, ¬ a < b → Nat.blt a b = false := by
    intro a b hc
    cases h : Nat.blt a b
    · rfl
    · exact absurd (lt_of_blt h) hc
  have blt' : ∀ {a b : ℕ}, a < b → Nat.blt a b = true := by intro a b hc; simpa [Nat.blt] using hc
  have pr : ∀ {a}, pairOK B a = true → a / B < B ∧ a % B < B ∧ a / B < a % B := by
    intro a h
    simp only [pairOK, Bool.and_eq_true] at h
    exact ⟨lt_of_blt h.1, Nat.mod_lt _ h0, lt_of_blt h.2⟩
  have peq : ∀ {a b : ℕ}, (a / B, a % B) = (b / B, b % B) → a = b := by
    intro a b h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    rw [← Nat.div_add_mod a B, ← Nat.div_add_mod b B, e1, e2]
  unfold genericVar at hv
  unfold val
  by_cases hc : v < B * B * B
  · rw [blt' hc, Bool.cond_true] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hv
    have ne : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := by rintro a b h rfl; simp at h
    rw [ite_eq_left hc]
    exact h1 _ _ _ (lt_of_blt a) (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) (ne b) (ne c) (ne d)
  rw [blt hc, Bool.cond_false] at hv
  rw [ite_eq_right hc]
  by_cases hc' : v < B * B * B + B * B * (B * B)
  · rw [blt' hc', Bool.cond_true, Bool.and_eq_true] at hv
    rw [ite_eq_left hc']
    obtain ⟨a1, a2, a3⟩ := pr hv.1
    obtain ⟨b1, b2, b3⟩ := pr hv.2
    generalize (v - B * B * B) / (B * B) = a at *
    generalize (v - B * B * B) % (B * B) = b at *
    unfold pcross
    by_cases hp : (a / B, a % B) = (b / B, b % B)
    · rw [← peq hp]
      obtain ⟨m, hm, m1, m2⟩ : ∃ m < B, m ≠ a / B ∧ m ≠ a % B := by
        generalize a / B = i at *
        generalize a % B = j at *
        by_cases q0 : 0 ≠ i ∧ 0 ≠ j
        · exact ⟨0, h0, q0⟩
        by_cases q1 : 1 ≠ i ∧ 1 ≠ j
        · exact ⟨1, by omega, q1⟩
        · exact ⟨2, by omega, by omega, by omega⟩
      exact (real_inner_self_pos.2 (cross_ne_zero (h1 _ _ m a1 a2 hm a3.ne m1.symm m2.symm))).ne'
    · exact h2 _ _ _ _ a1 a2 b1 b2 a3 b3 hp
  · rw [blt hc', Bool.cond_false] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨t, a⟩, b⟩, hne⟩ := hv
    rw [ite_eq_right hc']
    obtain ⟨a1, a2, a3⟩ := pr a
    obtain ⟨b1, b2, b3⟩ := pr b
    refine h4 t _ _ _ _ _ a1 a2 b1 b2 (Nat.mod_lt _ h0) a3 b3 fun e => ?_
    rw [peq e] at hne; simp at hne

/-- A certificate for solids in general position (`two = false`) or very general position (`two = true`). -/
theorem solids_of_cert {two : Bool} {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (rules : List Rule)
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : certOK two T rules = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (Rule.clause T), SatCl ρ cl) : ∀ (p : Fin V → ℝ³) (a : Fin F → ℝ³ →ᵃ[ℝ] ℝ), IsSolid I p a → InGeneralPosition a → (two = true → InVeryGeneralPosition a) →
      IsLocallyRupert (univ.image p) := by
  intro p a hS ⟨g1, g2⟩ g4
  obtain ⟨rfl, rfl, hI⟩ := hI
  choose N hN using fun f => Minimality.exists_normal_of_affine (a f)
  let q : ℕ → ℝ³ := fun v => if h : v < T.verts then p ⟨v, h⟩ else 0
  let n : ℕ → ℝ³ := fun f => if h : f < T.faces then N ⟨f, h⟩ else 0
  let c : ℕ → ℝ := fun f => if h : f < T.faces then -a ⟨f, h⟩ 0 else 0
  have hin : ∀ f y, ⟪N f, y⟫ = a f y + -a f 0 := fun f y => by
    have := hN f y 0; rw [sub_zero] at this; linarith
  have hli : ∀ f y, (a f).linear y = ⟪N f, y⟫ := fun f y => by
    have := (a f).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this, hN, sub_zero]
  have R : Realizes T q n c := by
    constructor
    all_goals
      intro f hf v hv h
      have e := hI ⟨f, hf⟩ ⟨v, hv⟩
      simp only [h] at e
      simp only [q, n, c, hf, hv, dite_eq_left, hin]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).1 (of_decide_eq_true e.symm)]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).2 (of_decide_eq_false e.symm)]
  have hd : ∀ i j k, i < T.faces → j < T.faces → k < T.faces → i ≠ j → i ≠ k → j ≠ k → det3 (n i) (n j) (n k) ≠ 0 := by
    intro i j k hi hj hk h1 h2 h3
    simp only [n, hi, hj, hk, dite_eq_left]
    exact det3_ne_zero_of_forms (hli _) (hli _) (hli _) (g1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (by simpa using h1) (by simpa using h2) (by simpa using h3))
  have hx : ∀ i j, i < T.faces → j < T.faces → i ≠ j → cross (n i) (n j) ≠ 0 := by
    intro i j hi hj h
    obtain ⟨m, hm, m1, m2⟩ : ∃ m < T.faces, m ≠ i ∧ m ≠ j := by
      by_cases q0 : 0 ≠ i ∧ 0 ≠ j
      · exact ⟨0, by omega, q0⟩
      by_cases q1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, q1⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    exact cross_ne_zero (hd i j m hi hj hm h m1.symm m2.symm)
  have o1 : ∀ i (hi : i < T.faces) x, (a ⟨i, hi⟩).linear x = ⟪n i, x⟫ := fun i hi x => by
    rw [hli]; simp only [n, hi, dite_eq_left]
  have pne : ∀ {i j k l : ℕ} (hi : i < T.faces) (hj : j < T.faces) (hk : k < T.faces) (hl : l < T.faces), i < j → k < l →
      (i, j) ≠ (k, l) → ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin T.faces)) ≠ {⟨k, hk⟩, ⟨l, hl⟩} := by
    intro i j k l hi hj hk hl hij hkl hne e
    have a1 : (⟨i, hi⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
    have a2 : (⟨j, hj⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at a1 a2
    apply hne
    ext <;> simp only <;> omega
  have z1 : ∀ i j (hi : i < T.faces), (a ⟨i, hi⟩).linear (cross (n i) (n j)) = 0 := fun i j hi => by
    rw [o1, inner_cross, CubeType.det3_self_left]
  have z2 : ∀ i j (hj : j < T.faces), (a ⟨j, hj⟩).linear (cross (n i) (n j)) = 0 := fun i j hj => by
    rw [o1, inner_cross, CubeType.det3_self_right]
  have hgen : ∀ v, genericVar two T.faces v = true → val T.faces n v ≠ 0 := fun v hv => by
    refine val_ne h3 hd (fun i j k l hi hj hk hl hij hkl hne => ?_) (fun ht i j k l m hi hj hk hl hm hij hkl hne => ?_) hv
    · exact g2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (by simpa using hij.ne) (by simpa using hkl.ne) (pne hi hj hk hl hij hkl hne) _ _
        (hx i j hi hj hij.ne) (hx k l hk hl hkl.ne) (z1 i j hi) (z2 i j hj) (z1 k l hk) (z2 k l hl)
    · exact det3_ne_zero_of_forms (fun _ => rfl) (fun _ => rfl) (o1 m hm)
        ((g4 ht).2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ ⟨m, hm⟩ (by simpa using hij.ne) (by simpa using hkl.ne)
          (pne hi hj hk hl hij hkl hne) _ _ (hx i j hi hj hij.ne) (hx k l hk hl hkl.ne) (z1 i j hi) (z2 i j hj) (z1 k l hk) (z2 k l hl))
  have e : univ.image p = Realizes.points T q := by
    ext x
    simp only [Realizes.points, mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, by simp only [q, v.2, dite_eq_left]⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, by simp only [q, hv, dite_eq_left]⟩
  rw [e]
  simp only [certOK, List.all_eq_true, Bool.and_eq_true] at hok
  refine isLocallyRupert_of_cert R hT rules (List.all_eq_true.2 fun r hr => (hok r hr).1) hun fun v hv => ?_
  obtain ⟨r, hr, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
  exact hgen _ ((hok r hr).2 l hl)

/-- **A certificate closes a combinatorial type.** -/
theorem genericSolids_of_cert {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (rules : List Rule)
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : certOK false T rules = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (Rule.clause T), SatCl ρ cl) : GenericSolidsAreLocallyRupert I :=
  fun p a h1 h2 => solids_of_cert I T rules hI h3 hT hok hun p a h1 h2 (by simp)

/-- **A certificate closes a combinatorial type, with the views next to `n k × (n p × n q)`.** -/
theorem veryGenericSolids_of_cert {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (rules : List Rule)
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : certOK true T rules = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (Rule.clause T), SatCl ρ cl) : VeryGenericSolidsAreLocallyRupert I :=
  fun p a h1 h2 => solids_of_cert I T rules hI h3 hT hok hun p a h1 h2.1 fun _ => h2

end Minimality.SignCert
