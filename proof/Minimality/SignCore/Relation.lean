module

public import Minimality.SignCore.NumbersSound

@[expose] public section

/-!
# Sign cores (4): atoms and relations

The atoms of a core are the keys in one packed number `K`, with 32 bits each, in descending order, so that `find` can look for a key by bisection. The first atom is the number 1.
A quantity is a sign and an atom.

There are three relations between the numbers of a solid, all of them for a linear function `f` on the vectors: the sum around a triangle, Cramer's rule for four basis vectors, and the
rule for a double cross product (which gives the inner product of two cross products, too).

A fourth rule isn't a sum: if two vectors are parallel, then `f` is zero at their cross product.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.SignCore

/-! ### Atoms -/

/-- The code of a key, in the base 128. -/
def Key.code : Key → ℕ
  | .dot a b => pack 0 a b 0 0
  | .det a b c => pack 1 a b c 0
  | .wedge a b c d => pack 2 a b c d
  | .one => 805306368
where
  /-- The number with these digits. -/
  pack (k a b c d : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul k 128) a) 128) b) 128) c) 128) d

/-- The digits are in range. -/
def Key.small : Key → Bool
  | .dot a b => Nat.blt (Nat.lor a b) 128
  | .det a b c => Nat.blt (Nat.lor (Nat.lor a b) c) 128
  | .wedge a b c d => Nat.blt (Nat.lor (Nat.lor a b) (Nat.lor c d)) 128
  | .one => true

/-- The key with this code. -/
def Key.decode (n : ℕ) : Key :=
  match n / 268435456 with
  | 0 => .dot (n / 2097152 % 128) (n / 16384 % 128)
  | 1 => .det (n / 2097152 % 128) (n / 16384 % 128) (n / 128 % 128)
  | 2 => .wedge (n / 2097152 % 128) (n / 16384 % 128) (n / 128 % 128) (n % 128)
  | _ => .one

theorem Key.decode_code {k : Key} (h : k.small = true) : decode k.code = k := by
  have split {a b : ℕ} (h : Nat.lor a b < 128) : a < 128 ∧ b < 128 := ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩
  have code (k a b c d : ℕ) : code.pack k a b c d = (((k * 128 + a) * 128 + b) * 128 + c) * 128 + d := rfl
  cases k with
  | dot a b =>
    obtain ⟨ha, hb⟩ := split (blt_iff.1 h)
    rw [Key.code, code, decode, show (((0 * 128 + a) * 128 + b) * 128 + 0) * 128 + 0 = a * 2097152 + b * 16384 by ring,
      show (a * 2097152 + b * 16384) / 268435456 = 0 by omega]
    refine congrArg₂ Key.dot ?_ ?_ <;> omega
  | det a b c =>
    obtain ⟨hab, hc⟩ := split (blt_iff.1 h)
    obtain ⟨ha, hb⟩ := split hab
    rw [Key.code, code, decode, show (((1 * 128 + a) * 128 + b) * 128 + c) * 128 + 0 = 268435456 + a * 2097152 + b * 16384 + c * 128 by ring,
      show (268435456 + a * 2097152 + b * 16384 + c * 128) / 268435456 = 1 by omega]
    show Key.det _ _ _ = _
    rw [show (268435456 + a * 2097152 + b * 16384 + c * 128) / 2097152 % 128 = a by omega,
      show (268435456 + a * 2097152 + b * 16384 + c * 128) / 16384 % 128 = b by omega,
      show (268435456 + a * 2097152 + b * 16384 + c * 128) / 128 % 128 = c by omega]
  | wedge a b c d =>
    obtain ⟨hab, hcd⟩ := split (blt_iff.1 h)
    obtain ⟨ha, hb⟩ := split hab
    obtain ⟨hc, hd⟩ := split hcd
    rw [Key.code, code, decode, show (((2 * 128 + a) * 128 + b) * 128 + c) * 128 + d = 2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d by ring,
      show (2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d) / 268435456 = 2 by omega]
    show Key.wedge _ _ _ _ = _
    rw [show (2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d) / 2097152 % 128 = a by omega,
      show (2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d) / 16384 % 128 = b by omega,
      show (2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d) / 128 % 128 = c by omega,
      show (2 * 268435456 + a * 2097152 + b * 16384 + c * 128 + d) % 128 = d by omega]
  | one => rfl

/-- The code of atom `i`. -/
def atom (K i : ℕ) : ℕ := Nat.land (Nat.shiftRight K (Nat.mul 32 i)) 4294967295

/-- The sign of atom `i`. -/
noncomputable def atomSign (v : ℕ → ℝ³) (K i : ℕ) : SignType := SignType.sign ((Key.decode (atom K i)).val v)

/-- The last atom whose code is at least `n`, by bisection. -/
def bisect (K n : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (fun i => i) fun b _ next i => force (Nat.add i b) fun j => bif Nat.ble n (atom K j) then next j else next i

/-- A sign and an atom. -/
abbrev Quantity := SignType × ℕ

/-- The first of the names whose key is an atom. -/
def find (K : ℕ) : List Name → Option Quantity :=
  List.rec none fun name _ rest => force name.2.code fun n => force (bisect K n [2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] 0) fun i =>
    bif Nat.beq (atom K i) n && name.2.small then some (name.1, i) else rest

theorem find_cons (K : ℕ) (s : SignType) (k : Key) (ns : List Name) : find K ((s, k) :: ns) =
    force k.code fun n => force (bisect K n [2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] 0) fun i =>
      bif Nat.beq (atom K i) n && k.small then some (s, i) else find K ns := rfl

theorem find_sound {v : ℕ → ℝ³} {K : ℕ} {r : ℝ} {s : SignType} {i : ℕ} : ∀ {ns : List Name}, AllNamed v r ns → find K ns = some (s, i) →
    SignType.sign r = s * atomSign v K i
  | [], _, h => by simp [find] at h
  | (t, k) :: ns, hn, h => by
    simp only [find_cons, force_eq] at h
    generalize bisect K k.code [2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] 0 = j at h
    cases hc : Nat.beq (atom K j) k.code && k.small <;> rw [hc] at h
    · exact find_sound (fun n hm => hn n (List.mem_cons_of_mem _ hm)) h
    · rw [Bool.and_eq_true] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [atomSign, Nat.eq_of_beq_eq_true hc.1, Key.decode_code hc.2]
      exact hn _ List.mem_cons_self

/-- The term `s p q`. -/
def term (K : ℕ) (s : SignType) (p q : List Name) : Term :=
  match find K p, find K q with
  | some (0, _), _ | _, some (0, _) => .mk 0 0 0
  | some (a, i), some (b, j) => .mk (s * (a * b)) i j
  | _, _ => .unknown

theorem term_sound {v : ℕ → ℝ³} {K : ℕ} {s : SignType} {p q : List Name} {a b c : ℝ} (hp : AllNamed v a p) (hq : AllNamed v b q)
    (hc : SignType.sign c = s * SignType.sign (a * b)) : (term K s p q).Value (atomSign v K) c := by
  unfold term
  split
  · rename_i h
    show _ = 0 * _
    rw [hc, sign_mul, find_sound hp h, show SignType.zero = 0 from rfl, zero_mul, zero_mul, mul_zero, zero_mul]
  · rename_i h _
    show _ = 0 * _
    rw [hc, sign_mul, find_sound hq h, show SignType.zero = 0 from rfl, zero_mul, mul_zero, mul_zero, zero_mul]
  · rename_i _ _ h h'
    show _ = _ * _
    rw [hc, sign_mul, find_sound hp h, find_sound hq h']
    simp only [mul_assoc, mul_left_comm]
  · trivial

/-! ### Linear functions -/

/-- A linear function on the vectors: the inner product with `u`, the determinant with `u` and `v`, or `w ↦ ⟪u × v, u × w⟫`. -/
inductive Functional where
  | dot (u : ℕ)
  | det (u v : ℕ)
  | wedge (u v : ℕ)

/-- The vector whose inner product with `w` is the value at `w`. -/
noncomputable def Functional.grad (v : ℕ → ℝ³) : Functional → ℝ³
  | .dot a => v a
  | .det a b => cross (v a) (v b)
  | .wedge a b => cross (cross (v a) (v b)) (v a)

/-- Names of the value at a basis vector. -/
def Functional.names (F : List Face) : Functional → ℕ → List Name
  | .dot a, w => dotNames F a w
  | .det a b, w => detNames F a b w
  | .wedge a b, w => wedgeNames F a b a w

/-- `⟪(u × v) × w, z⟫ = ⟪u × v, w × z⟫`. -/
theorem inner_cross_cross (u v w z : ℝ³) : ⟪cross (cross u v) w, z⟫ = ⟪cross u v, cross w z⟫ := by
  simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

variable {F : List Face} {x N : ℕ → ℝ³}

theorem Functional.names_sound (hS : Solid F x N) (f : Functional) (w : ℕ) :
    AllNamed (vec x N) ⟪f.grad (vec x N), vec x N w⟫ (f.names F w) := by
  cases f with
  | dot a => exact dotNames_sound hS a w
  | det a b => exact detNames_sound hS a b w
  | wedge a b => rw [Functional.grad, inner_cross_cross]; exact wedgeNames_sound hS a b a w

/-! ### Relations -/

/-- A relation: `f (a - b) + f (b - c) = f (a - c)`, or Cramer's rule, or `f ((a × b) × c) = ⟪a, c⟫ f b - ⟪b, c⟫ f a`. -/
inductive Relation where
  | triangle (f : Functional) (a b c : ℕ)
  | cramer (f : Functional) (a b c d : ℕ)
  | double (f : Functional) (a b c : ℕ)

/-- Names of `f ((a × b) × c)`. -/
def doubleNames (F : List Face) (a b c : ℕ) : Functional → List Name
  | .dot u => wedgeNames F a b c u
  | .det u v => match dir F a b with
    | some (s, e) => scale s (wedgeNames F e c u v)
    | none => []
  | .wedge _ _ => []

/-- The terms of a relation. Their sum is zero. -/
def Relation.terms (F : List Face) (K : ℕ) : Relation → List Term
  | .triangle f a b c => [term K 1 (f.names F (edge a b)) [(1, .one)], term K 1 (f.names F (edge b c)) [(1, .one)], term K (-1) (f.names F (edge a c)) [(1, .one)]]
  | .cramer f a b c d => [term K 1 (detNames F b c d) (f.names F a), term K (-1) (detNames F a c d) (f.names F b),
      term K 1 (detNames F a b d) (f.names F c), term K (-1) (detNames F a b c) (f.names F d)]
  | .double f a b c => [term K (-1) (doubleNames F a b c f) [(1, .one)], term K 1 (dotNames F a c) (f.names F b), term K (-1) (dotNames F b c) (f.names F a)]

theorem doubleNames_sound (hS : Solid F x N) (f : Functional) (a b c : ℕ) :
    AllNamed (vec x N) ⟪f.grad (vec x N), cross (cross (vec x N a) (vec x N b)) (vec x N c)⟫ (doubleNames F a b c f) := by
  cases f with
  | dot u => rw [Functional.grad, real_inner_comm, inner_cross_cross]; exact wedgeNames_sound hS a b c u
  | det u v =>
    simp only [doubleNames]
    split
    · rename_i s e h
      obtain ⟨k, hk, hs⟩ := dir_sound hS h
      refine allNamed_scale ?_ (wedgeNames_sound hS e c u v)
      rw [← hs, ← sign_mul, hk, Functional.grad]
      congr 1
      simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [AllNamed]
  | wedge u v => simp [doubleNames, AllNamed]

theorem Relation.terms_sound (hS : Solid F x N) (K : ℕ) (r : Relation) (hr : ∀ f a b c, r = .triangle f a b c → a < 8 ∧ b < 8 ∧ c < 8) :
    (Constraint.relation (r.terms F K)).Holds (atomSign (vec x N) K) := by
  have one : AllNamed (vec x N) 1 [(1, .one)] := allNamed_one sign_one
  have pos {a b : ℝ} : SignType.sign (a * b) = 1 * SignType.sign (a * b) := (one_mul _).symm
  have neg {a b : ℝ} : SignType.sign (-(a * b)) = -1 * SignType.sign (a * b) := by rw [Left.sign_neg, neg_one_mul]
  cases r with
  | triangle f a b c =>
    obtain ⟨ha, hb, hc⟩ := hr f a b c rfl
    refine ⟨[_, _, _], .cons (term_sound (f.names_sound hS _) one pos) (.cons (term_sound (f.names_sound hS _) one pos)
      (.cons (term_sound (f.names_sound hS _) one neg) .nil)), ?_⟩
    simp only [vec_edge ha hb, vec_edge hb hc, vec_edge ha hc, inner_sub_right, List.sum_cons, List.sum_nil]; ring
  | cramer f a b c d =>
    refine ⟨[_, _, _, _], .cons (term_sound (detNames_sound hS _ _ _) (f.names_sound hS _) pos) (.cons (term_sound (detNames_sound hS _ _ _) (f.names_sound hS _) neg)
      (.cons (term_sound (detNames_sound hS _ _ _) (f.names_sound hS _) pos) (.cons (term_sound (detNames_sound hS _ _ _) (f.names_sound hS _) neg) .nil))), ?_⟩
    simp only [List.sum_cons, List.sum_nil, det3_expand, inner_coords]; ring
  | double f a b c =>
    refine ⟨[_, _, _], .cons (term_sound (doubleNames_sound hS f a b c) one neg) (.cons (term_sound (dotNames_sound hS _ _) (f.names_sound hS _) pos)
      (.cons (term_sound (dotNames_sound hS _ _) (f.names_sound hS _) neg) .nil)), ?_⟩
    simp only [List.sum_cons, List.sum_nil, inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

/-! ### Parallel vectors -/

/-- Names of `f (a × b)`. -/
def crossNames (F : List Face) (a b : ℕ) : Functional → List Name
  | .dot c => detNames F a b c
  | .det c d => wedgeNames F c d a b
  | .wedge _ _ => []

theorem crossNames_sound (hS : Solid F x N) (f : Functional) (a b : ℕ) :
    AllNamed (vec x N) ⟪f.grad (vec x N), cross (vec x N a) (vec x N b)⟫ (crossNames F a b f) := by
  cases f with
  | dot c =>
    rw [Functional.grad, show ⟪vec x N c, cross (vec x N a) (vec x N b)⟫ = det3 (vec x N a) (vec x N b) (vec x N c) by
      simp only [det3_expand, inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring]
    exact detNames_sound hS a b c
  | det c d => exact wedgeNames_sound hS c d a b
  | wedge c d => simp [crossNames, AllNamed]

/-- A state that is impossible: `|a × b|²` is zero, but not `f (a × b)`. -/
def parallelState (F : List Face) (K : ℕ) (f : Functional) (a b : ℕ) : Option ℕ :=
  match find K (wedgeNames F a b a b), find K (crossNames F a b f) with
  | some (_, i), some (s, j) => match s with
    | 0 => none
    | _ => some (Nat.lor (fact 5 i) (fact 2 j))
  | _, _ => none

theorem parallelState_sound (hS : Solid F x N) {K : ℕ} {f : Functional} {a b C : ℕ} (h : parallelState F K f a b = some C) : ¬ Valid (atomSign (vec x N) K) C := by
  unfold parallelState at h
  split at h
  · rename_i i s j hi hj
    have hs : s ≠ 0 := by rintro rfl; simp at h
    obtain rfl : Nat.lor (fact 5 i) (fact 2 j) = C := by revert h; cases s <;> simp at hs ⊢
    intro hC
    have facts {m k : ℕ} (h : Valid (atomSign (vec x N) K) (fact m k)) : m.testBit (bit (atomSign (vec x N) K k)) = false := by
      have := h k
      rwa [show fact m k = m <<< (32 + 3 * k) from rfl, Nat.testBit_shiftLeft, ← Nat.add_assoc, Nat.add_sub_cancel_left, decide_eq_true (Nat.le_add_right _ _), Bool.true_and] at this
    have split (k : ℕ) := (Nat.testBit_or (fact 5 i) (fact 2 j) k).symm.trans (show (fact 5 i ||| fact 2 j).testBit k = _ from rfl)
    have h1 : atomSign (vec x N) K i = 0 := by
      have := facts fun k => (Bool.or_eq_false_iff.1 ((split _).trans (hC k))).1
      revert this; cases atomSign (vec x N) K i <;> decide
    have h2 : atomSign (vec x N) K j ≠ 0 := by
      have := facts fun k => (Bool.or_eq_false_iff.1 ((split _).trans (hC k))).2
      revert this; cases atomSign (vec x N) K j <;> decide
    have hw := find_sound (wedgeNames_sound hS a b a b) hi
    rw [h1, mul_zero, sign_eq_zero_iff, inner_self_eq_zero] at hw
    have hq := find_sound (crossNames_sound hS f a b) hj
    rw [hw, inner_zero_right, sign_zero] at hq
    exact mul_ne_zero hs h2 hq.symm
  · simp at h

end Minimality.SignCore
