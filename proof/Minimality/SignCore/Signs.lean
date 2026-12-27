module

public import MathlibSubset

@[expose] public section

/-!
# Sign cores (1): refutations with the signs of numbers

Some real numbers, the atoms, have unknown signs `σ i`. A state is a set of facts "atom `i` does not have the sign `s`", stored as the bit `32 + 3 i + s` of a
natural number (`s` is 0, 1, 2 for negative, zero, positive). It is `Valid` if its facts are true. What we know about the atoms are constraints:

* a clause `C`: the facts of the state `C` are not all true;
* a relation: a sum of terms is zero, where a term is a product of two atoms or its negative.

A lemma is a new clause `C`. Its proof starts from the state `C` and adds facts, each of them by one constraint, until a constraint is violated. `follow` (in `Check`) runs such a proof and
`follow_sound` says that it can be trusted.

The lowest 32 bits of a state say nothing; they are a label. The kernel looks up the terms that it has evaluated by a hash, and the hash of a number depends only on its lowest 64
bits. Without labels most states would have the same hash, and the time would grow with the square of their number.
-/

namespace Minimality.SignCore

/-- The position of a sign among the three bits of an atom. -/
def bit : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- The facts of the state are true: no atom has a sign that the state excludes. -/
def Valid (σ : ℕ → SignType) (S : ℕ) : Prop := ∀ i, S.testBit (32 + (3 * i + bit (σ i))) = false

/-- The digit number `i` in base 8. -/
def at3 (S i : ℕ) : ℕ := Nat.land (Nat.shiftRight S (Nat.mul 3 i)) 7

/-- The digit `m` at the place `i`. -/
def put (m i : ℕ) : ℕ := Nat.shiftLeft m (Nat.mul 3 i)

/-- The excluded signs of the atom `i`. -/
def factsAt (S i : ℕ) : ℕ := Nat.land (Nat.shiftRight S (Nat.add 32 (Nat.mul 3 i))) 7

/-- The state that excludes the set `m` of signs for the atom `i`. -/
def fact (m i : ℕ) : ℕ := Nat.shiftLeft m (Nat.add 32 (Nat.mul 3 i))

/-- A state without facts. -/
def label (n : ℕ) : ℕ := Nat.land n 4294967295

/-- Evaluates a number before it is used. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

@[simp] theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

theorem bit_lt (s : SignType) : bit s < 3 := by cases s <;> decide

theorem testBit_at3 (S i : ℕ) {b : ℕ} (hb : b < 3) : (at3 S i).testBit b = S.testBit (3 * i + b) := by
  have h7 : (7 : ℕ).testBit b = true := by interval_cases b <;> rfl
  show (S >>> (3 * i) &&& 7).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h7, Bool.and_true]

theorem at3_lt (S i : ℕ) : at3 S i < 8 := Nat.lt_succ_of_le Nat.and_le_right

theorem testBit_factsAt (S i : ℕ) {b : ℕ} (hb : b < 3) : (factsAt S i).testBit b = S.testBit (32 + (3 * i + b)) := by
  have h7 : (7 : ℕ).testBit b = true := by interval_cases b <;> rfl
  show (S >>> (32 + 3 * i) &&& 7).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h7, Bool.and_true, Nat.add_assoc]

theorem factsAt_lt (S i : ℕ) : factsAt S i < 8 := Nat.lt_succ_of_le Nat.and_le_right

theorem Valid.factsAt {σ : ℕ → SignType} {S : ℕ} (h : Valid σ S) (i : ℕ) : (factsAt S i).testBit (bit (σ i)) = false := by
  rw [testBit_factsAt _ _ (bit_lt _), h i]

theorem valid_label (σ : ℕ → SignType) (n : ℕ) : Valid σ (label n) := fun i => by
  show (n &&& 4294967295).testBit _ = false
  rw [Nat.testBit_and, Nat.testBit_lt_two_pow (x := 4294967295) (lt_of_lt_of_le (b := 2 ^ 32) (by norm_num) (Nat.pow_le_pow_right two_pos (by omega))), Bool.and_false]

theorem valid_or {σ : ℕ → SignType} {S T : ℕ} (hS : Valid σ S) (hT : Valid σ T) : Valid σ (Nat.lor S T) := fun i => by
  show (S ||| T).testBit _ = false
  rw [Nat.testBit_or, hS i, hT i]; rfl

/-- What a set at one atom says. -/
theorem valid_put {σ : ℕ → SignType} {m i : ℕ} (hm : m < 8) (h : m.testBit (bit (σ i)) = false) : Valid σ (fact m i) := fun j => by
  show (m <<< (32 + 3 * i)).testBit _ = false
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Nat.testBit_lt_two_pow (x := m) (lt_of_lt_of_le (b := 2 ^ 3) (by omega) (Nat.pow_le_pow_right two_pos (by omega)))]; simp
  · rw [show 32 + (3 * i + bit (σ i)) - (32 + 3 * i) = bit (σ i) by omega, h, Bool.and_false]
  · have := bit_lt (σ j)
    rw [decide_eq_false (by omega)]; rfl

/-! ### Terms -/

/-- The excluded signs of `s a b`, if those of `a` and `b` are the sets `x` and `y`: three bits from the place `3 (64 s + 8 x + y)`. -/
def productTable : ℕ :=
  0xffffffee9ca0f6db6de69820fac688ea8480f2c208e28000fffffff6db6df6db6df6db6df6db6df6db6df6db6df6db6dfffffffac688f6db6df2c208ee9ca0ea8480e69820e28000

/-- A term: a sign times a product of two atoms, or a number about which nothing is known. -/
inductive Term where
  | unknown
  | mk (s : SignType) (i j : ℕ)

/-- The signs that a term can't have in this state. -/
def Term.excluded (S : ℕ) : Term → ℕ
  | .unknown => 0
  | .mk s i j => at3 productTable (Nat.add (Nat.mul 64 (bit s)) (Nat.add (Nat.mul 8 (factsAt S i)) (factsAt S j)))

/-- The number `r` is a value of the term. -/
def Term.Value (σ : ℕ → SignType) : Term → ℝ → Prop
  | .unknown, _ => True
  | .mk s i j, r => SignType.sign r = s * (σ i * σ j)

private theorem productTable_ok : ∀ s a b : SignType, ∀ x < 8, ∀ y < 8, x.testBit (bit a) = false → y.testBit (bit b) = false →
    (at3 productTable (64 * bit s + (8 * x + y))).testBit (bit (s * (a * b))) = false := by decide +kernel

theorem Term.excluded_sound {σ : ℕ → SignType} {S : ℕ} (hS : Valid σ S) {t : Term} {r : ℝ} (h : t.Value σ r) :
    (t.excluded S).testBit (bit (SignType.sign r)) = false := by
  cases t with
  | unknown => exact Nat.zero_testBit _
  | mk s i j =>
    rw [show SignType.sign r = _ from h]
    exact productTable_ok _ _ _ _ (factsAt_lt _ _) _ (factsAt_lt _ _) (hS.factsAt i) (hS.factsAt j)

/-! ### Constraints -/

/-- A state that is impossible, or terms whose sum is zero. -/
inductive Constraint where
  | clause (C : ℕ)
  | relation (ts : List Term)

/-- What a constraint says. -/
def Constraint.Holds (σ : ℕ → SignType) : Constraint → Prop
  | .clause C => ¬ Valid σ C
  | .relation ts => ∃ rs : List ℝ, List.Forall₂ (Term.Value σ) ts rs ∧ rs.sum = 0

/-- The signs that no term has, and those that some term does not have. -/
def common (S : ℕ) : List Term → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (fun A O k => k A O) fun t _ next A O k => force (t.excluded S) fun e => next (Nat.land A e) (Nat.lor O e) k

theorem common_cons (S : ℕ) (t : Term) (ts : List Term) (A O : ℕ) (k : ℕ → ℕ → Bool) :
    common S (t :: ts) A O k = force (t.excluded S) fun e => common S ts (Nat.land A e) (Nat.lor O e) k := rfl

/-- The constraint is violated in this state: all the facts of the clause are there; or the terms of the relation are all nonnegative, or all nonpositive, and not all zero. -/
def Constraint.violated (S : ℕ) : Constraint → Bool
  | .clause C => Nat.beq (Nat.land C S) C
  | .relation ts => common S ts 7 0 fun A O => !Nat.beq (Nat.land A 5) 0 && !Nat.beq (Nat.land O 2) 0

private theorem common_sound {S : ℕ} {k : ℕ → ℕ → Bool} : ∀ {ts : List Term} {A O : ℕ}, common S ts A O k = true →
    ∃ A' O', k A' O' = true ∧ (∀ b, A'.testBit b = true → A.testBit b = true ∧ ∀ t ∈ ts, (t.excluded S).testBit b = true) ∧
      ∀ b, O'.testBit b = true → O.testBit b = true ∨ ∃ t ∈ ts, (t.excluded S).testBit b = true
  | [], A, O, h => ⟨A, O, h, by simp, by simp⟩
  | t :: ts, A, O, h => by
    rw [common_cons, force_eq] at h
    obtain ⟨A', O', hk, hA, hO⟩ := common_sound h
    refine ⟨A', O', hk, fun b hb => ?_, fun b hb => ?_⟩
    · have ⟨h1, h2⟩ := hA b hb
      have h1 : (A &&& t.excluded S).testBit b = true := h1
      rw [Nat.testBit_and, Bool.and_eq_true] at h1
      exact ⟨h1.1, List.forall_mem_cons.2 ⟨h1.2, h2⟩⟩
    · rcases hO b hb with h1 | ⟨u, hu, h1⟩
      · have h1 : (O ||| t.excluded S).testBit b = true := h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        exact h1.imp id fun h1 => ⟨t, List.mem_cons_self, h1⟩
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h1⟩

/-- Numbers of one sign that are not all zero have a sum that is not zero. -/
private theorem sum_pos_of {ts : List Term} {rs : List ℝ} {P : Term → ℝ → Prop} (h : List.Forall₂ P ts rs) (h0 : ∀ t r, t ∈ ts → P t r → 0 ≤ r)
    (h1 : ∃ t ∈ ts, ∀ r, P t r → r ≠ 0) : 0 < rs.sum := by
  have nonneg : ∀ {ts : List Term} {rs : List ℝ}, List.Forall₂ P ts rs → (∀ t r, t ∈ ts → P t r → 0 ≤ r) → 0 ≤ rs.sum := by
    intro ts rs h
    induction h with
    | nil => simp
    | cons h _ ih =>
      intro h0
      rw [List.sum_cons]
      exact add_nonneg (h0 _ _ List.mem_cons_self h) (ih fun t r ht => h0 t r (List.mem_cons_of_mem _ ht))
  induction h with
  | nil => obtain ⟨t, ht, -⟩ := h1; simp at ht
  | @cons t r ts rs h hs ih =>
    have a := h0 _ _ List.mem_cons_self h
    have b := nonneg hs fun t r ht => h0 t r (List.mem_cons_of_mem _ ht)
    rw [List.sum_cons]
    obtain ⟨u, hu, h1⟩ := h1
    rcases List.mem_cons.1 hu with rfl | hu
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne a (h1 r h).symm) b
    · exact add_pos_of_nonneg_of_pos a (ih (fun t r ht => h0 t r (List.mem_cons_of_mem _ ht)) ⟨u, hu, h1⟩)

theorem Constraint.violated_sound {σ : ℕ → SignType} {S : ℕ} (hS : Valid σ S) {c : Constraint} (h : c.violated S = true) : ¬ c.Holds σ := by
  cases c with
  | clause C =>
    refine not_not.2 fun i => ?_
    rw [← show C &&& S = C from Nat.eq_of_beq_eq_true h, Nat.testBit_and, hS i, Bool.and_false]
  | relation ts =>
    rintro ⟨rs, hr, h0⟩
    obtain ⟨A, O, hk, hA, hO⟩ := common_sound h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    have hz : ∃ t ∈ ts, ∀ r, t.Value σ r → r ≠ 0 := by
      have h2 : O.testBit 1 = true := by
        by_contra hn
        have : O &&& 2 = 0 := by
          refine Nat.eq_of_testBit_eq fun b => ?_
          rw [Nat.testBit_and, show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hb : 1 = b
          · subst hb; simpa using hn
          · simp [hb]
        exact absurd hk.2 (by rw [show Nat.land O 2 = O &&& 2 from rfl, this]; decide)
      obtain ⟨t, ht, h2⟩ := (hO 1 h2).resolve_left (by simp)
      refine ⟨t, ht, fun r hv hr => ?_⟩
      have := t.excluded_sound hS hv
      rw [hr, sign_zero] at this
      exact absurd h2 (by rw [show (1 : ℕ) = bit 0 from rfl, this]; decide)
    have hs : A.testBit 0 = true ∨ A.testBit 2 = true := by
      by_contra hn
      push Not at hn
      have : A &&& 5 = 0 := by
        refine Nat.eq_of_testBit_eq fun b => ?_
        rw [Nat.testBit_and, Nat.zero_testBit]
        rcases b with _ | _ | _ | b
        · simp [hn.1]
        · simp [show (5 : ℕ).testBit 1 = false from rfl]
        · simp [hn.2]
        · rw [Nat.testBit_lt_two_pow (x := 5) (lt_of_lt_of_le (b := 2 ^ 3) (by norm_num) (Nat.pow_le_pow_right two_pos (by omega)))]; simp
      exact absurd hk.1 (by rw [show Nat.land A 5 = A &&& 5 from rfl, this]; decide)
    rcases hs with hs | hs
    · refine (sum_pos_of hr (fun t r ht hv => ?_) hz).ne' h0
      by_contra hr
      have := t.excluded_sound hS hv
      rw [sign_neg (not_le.1 hr)] at this
      exact absurd ((hA 0 hs).2 t ht) (by rw [show (0 : ℕ) = bit (-1) from rfl, this]; decide)
    · have h0' : (rs.map fun r => -r).sum = 0 :=
        (map_list_sum (-AddMonoidHom.id ℝ) rs).symm.trans (by simp [h0])
      refine (sum_pos_of (P := fun t r => t.Value σ (-r)) (List.forall₂_map_right_iff.2 (hr.imp fun t r h => by rwa [neg_neg]))
        (fun t r ht hv => ?_) (hz.imp fun t h => ⟨h.1, fun r hv => neg_ne_zero.1 (h.2 _ hv)⟩)).ne' h0'
      by_contra hr
      have := t.excluded_sound hS hv
      rw [sign_pos (neg_pos.2 (not_le.1 hr))] at this
      exact absurd ((hA 2 hs).2 t ht) (by rw [show (2 : ℕ) = bit 1 from rfl, this]; decide)

/-- **One step.** If the constraint is violated as soon as atom `i` has a sign in `m`, then it has none of them. -/
theorem valid_step {σ : ℕ → SignType} {S : ℕ} (hS : Valid σ S) {c : Constraint} (hc : c.Holds σ) {m i : ℕ} (hm : m < 8)
    (h : c.violated (Nat.lor S (fact (Nat.xor 7 m) i)) = true) : Valid σ (Nat.lor S (fact m i)) := by
  refine valid_or hS (valid_put hm ?_)
  by_contra hn
  refine Constraint.violated_sound (valid_or hS (valid_put (Nat.xor_lt_two_pow (n := 3) (by norm_num) hm) ?_)) h hc
  have : (7 : ℕ).testBit (bit (σ i)) = true := by cases σ i <;> rfl
  rw [Nat.testBit_xor, this, Bool.not_eq_false _ |>.mp hn]; rfl

/-! ### The constraints that are known -/

/-- The known constraints by number, the lowest bit first. -/
inductive Known where
  | none
  | one (c : Constraint)
  | node (a b : Known)

/-- Everything known is true. -/
def Known.Holds (σ : ℕ → SignType) : Known → Prop
  | .none => True
  | .one c => c.Holds σ
  | .node a b => a.Holds σ ∧ b.Holds σ

/-- The constraint with the number `n`; one that says nothing if there is none. (This and the other functions that run for every number of a core use recursors, because the kernel
needs less time for them than for a recursive definition.) -/
noncomputable def Known.get : Known → ℕ → Constraint :=
  Known.rec (fun _ => .relation []) (fun c _ => c)
    fun _ _ left right n => bif Nat.beq (Nat.land n 1) 0 then left (Nat.shiftRight n 1) else right (Nat.shiftRight n 1)

/-- With the constraint `c` as number `n`. -/
def Known.insert (c : Constraint) : ℕ → Known → ℕ → Known
  | 0, _, _ => .one c
  | d + 1, .node a b, n => bif Nat.beq (Nat.land n 1) 0 then .node (a.insert c d (Nat.shiftRight n 1)) b else .node a (b.insert c d (Nat.shiftRight n 1))
  | d + 1, _, n => bif Nat.beq (Nat.land n 1) 0 then .node (Known.none.insert c d (Nat.shiftRight n 1)) .none else .node .none (Known.none.insert c d (Nat.shiftRight n 1))

/-! The kernel evaluates only what it needs, so without care it would find the same constraint again and again. These functions pass on evaluated terms, constraints and trees. -/

def Term.evaluated {α : Type} (k : Term → α) : Term → α
  | .unknown => k .unknown
  | .mk s i j => force i fun i => force j fun j => match s with
    | 0 => k (.mk 0 i j)
    | 1 => k (.mk 1 i j)
    | -1 => k (.mk (-1) i j)

def evaluated {α : Type} : List Term → (List Term → α) → α :=
  List.rec (fun k => k []) fun t _ next k => t.evaluated fun t => next fun ts => k (t :: ts)

theorem evaluated_cons {α : Type} (t : Term) (ts : List Term) (k : List Term → α) :
    evaluated (t :: ts) k = t.evaluated fun t => evaluated ts fun ts => k (t :: ts) := rfl

/-- `insert`, and then `k` for the evaluated tree. -/
noncomputable def insertThen {α : Type} (c : Constraint) : ℕ → Known → ℕ → (Known → α) → α :=
  Nat.rec (fun _ _ k => k (.one c)) fun _ next t n k => force (Nat.shiftRight n 1) fun m =>
    let on (a b : Known) : α := bif Nat.beq (Nat.land n 1) 0 then next a m fun a => k (.node a b) else next b m fun b => k (.node a b)
    Known.rec (on .none .none) (fun _ => on .none .none) (fun a b _ _ => on a b) t

theorem Term.evaluated_eq {α : Type} (k : Term → α) (t : Term) : t.evaluated k = k t := by
  cases t with
  | unknown => rfl
  | mk s i j => simp only [Term.evaluated, force_eq]; cases s <;> rfl

theorem evaluated_eq {α : Type} : ∀ (ts : List Term) (k : List Term → α), evaluated ts k = k ts
  | [], _ => rfl
  | t :: ts, k => by rw [evaluated_cons, Term.evaluated_eq, evaluated_eq ts]

theorem insertThen_eq {α : Type} (c : Constraint) : ∀ (d : ℕ) (t : Known) (n : ℕ) (k : Known → α), insertThen c d t n k = k (t.insert c d n)
  | 0, _, _, _ => rfl
  | d + 1, t, n, k => by
    have on (a b : Known) : force (Nat.shiftRight n 1) (fun m => bif Nat.beq (Nat.land n 1) 0 then insertThen c d a m fun a => k (.node a b)
        else insertThen c d b m fun b => k (.node a b)) =
        k (bif Nat.beq (Nat.land n 1) 0 then .node (a.insert c d (Nat.shiftRight n 1)) b else .node a (b.insert c d (Nat.shiftRight n 1))) := by
      rw [force_eq]
      cases Nat.beq (Nat.land n 1) 0
      · exact insertThen_eq c d _ _ _
      · exact insertThen_eq c d _ _ _
    cases t with
    | none => exact on .none .none
    | one => exact on .none .none
    | node a b => exact on a b

theorem Known.get_holds {σ : ℕ → SignType} : ∀ (k : Known) (n : ℕ), k.Holds σ → (k.get n).Holds σ
  | .none, _, _ => ⟨[], .nil, rfl⟩
  | .one _, _, h => h
  | .node a b, n, h => by
    show (bif Nat.beq (Nat.land n 1) 0 then a.get (Nat.shiftRight n 1) else b.get (Nat.shiftRight n 1)).Holds σ
    cases Nat.beq (Nat.land n 1) 0
    · exact b.get_holds _ h.2
    · exact a.get_holds _ h.1

theorem Known.insert_holds {σ : ℕ → SignType} {c : Constraint} (hc : c.Holds σ) : ∀ (d : ℕ) (k : Known) (n : ℕ), k.Holds σ → (k.insert c d n).Holds σ
  | 0, _, _, _ => hc
  | d + 1, .node a b, n, h => by
    rw [Known.insert]
    cases Nat.beq (Nat.land n 1) 0
    · exact ⟨h.1, b.insert_holds hc d _ h.2⟩
    · exact ⟨a.insert_holds hc d _ h.1, h.2⟩
  | d + 1, .none, n, _ | d + 1, .one _, n, _ => by
    rw [Known.insert]
    · cases Nat.beq (Nat.land n 1) 0
      · exact ⟨trivial, Known.none.insert_holds hc d _ trivial⟩
      · exact ⟨Known.none.insert_holds hc d _ trivial, trivial⟩
    · simp

end Minimality.SignCore
