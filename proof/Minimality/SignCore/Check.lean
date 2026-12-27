module

public import Minimality.SignCore.Leaf

@[expose] public section

/-!
# Sign cores (6): the checker

A core is a list of numbers, one for each constraint: a relation, a leaf with the clause that it proves, a pair of vectors that may be parallel, or a lemma with the constraints from
which it follows. `check` reads and checks them one after the other. If one of them is the empty clause, then every solid of the type has an inward motion (`check_sound`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.SignCore

/-! ### Reading numbers -/

/-- Takes the lowest digit in the base `b` off a number. -/
def digit {α : Type} (b E : ℕ) (k : ℕ → ℕ → α) : α := force (Nat.mod E b) fun d => force (Nat.div E b) fun E => k d E

/-- Three digits. -/
def digits3 {α : Type} (E : ℕ) (k : ℕ → ℕ → ℕ → ℕ → α) : α := digit 128 E fun a E => digit 128 E fun b E => digit 128 E fun c E => k a b c E

def readSign : ℕ → SignType
  | 0 => 0
  | 1 => 1
  | _ => -1

/-- A linear function: its kind and two basis vectors. -/
def readFunctional {α : Type} (E : ℕ) (k : Functional → ℕ → α) : α :=
  digits3 E fun t u v E => k (match t with | 0 => .dot u | 1 => .det u v | _ => .wedge u v) E

def readRelation (E : ℕ) : Relation :=
  digit 4 E fun t E => readFunctional E fun f E => digits3 E fun a b c d => match t with
    | 0 => .triangle f (Nat.mod a 8) (Nat.mod b 8) (Nat.mod c 8)
    | 1 => .cramer f a b c d
    | _ => .double f a b c

/-- The points of an outline. -/
def readPoints {α : Type} : ℕ → ℕ → (List ℕ → ℕ → α) → α
  | 0, E, k => k [] E
  | n + 1, E, k => digit 8 E fun p E => readPoints n E fun ps E => k (p :: ps) E

def readLeaf {α : Type} (E : ℕ) (k : Leaf → ℕ → α) : α :=
  readFunctional E fun f E => readFunctional E fun g E => digit 4 E fun turn E => digit 4 E fun tilt E => digit 16 E fun n E =>
    digit 4 E fun split E => digit 8 E fun side E => digit 8 E fun corner E => digit 8 E fun m E => readPoints m E fun ps E =>
      k ⟨f, g, readSign turn, n, readSign tilt, readSign split, side, corner, ps⟩ E

/-- A clause of `n` atoms, each with a set of signs, joined to `C`. An atom has the 12 bits after the 3 bits of its set. -/
def readClause {α : Type} (n C E : ℕ) (k : ℕ → ℕ → α) : α :=
  Nat.rec k (fun _ next C E => digit 32768 E fun q E => force (Nat.lor C (fact (Nat.land q 7) (Nat.shiftRight q 3))) fun C => next C E) n C E

theorem readClause_zero {α : Type} (C E : ℕ) (k : ℕ → ℕ → α) : readClause 0 C E k = k C E := rfl

theorem readClause_succ {α : Type} (n C E : ℕ) (k : ℕ → ℕ → α) : readClause (n + 1) C E k =
    digit 32768 E fun q E => force (Nat.lor C (fact (Nat.land q 7) (Nat.shiftRight q 3))) fun C => readClause n C E k := rfl

/-! ### Lemmas -/

/-- The depth of the tree of the known constraints. -/
def depth : ℕ := 14

/-- Runs `n` steps from the state `S`, and tells whether they end in a contradiction. A step with a clause of which all but one atom are used up names this atom, and gives the facts
about it. For a relation the step has 6 bits: 3 for the signs that an atom doesn't have, 1 for the factor that is this atom, and 2 for the term. -/
noncomputable def follow (db : Known) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ next S E => digit 16384 E fun c E => Constraint.rec
    (fun C => (Constraint.clause C).violated S || digit 4096 E fun i E => force (factsAt C i) fun g => (Constraint.clause C).violated (Nat.lor S (fact g i)) &&
      force (Nat.lor S (fact (Nat.xor 7 g) i)) fun S => next S E)
    (fun ts => digit 64 E fun q E => Term.rec false
      (fun _ i j => force (bif Nat.beq (Nat.land q 8) 0 then i else j) fun i => (Constraint.relation ts).violated (Nat.lor S (fact (Nat.xor 7 (Nat.land q 7)) i)) &&
        (Nat.beq (Nat.land q 7) 7 || force (Nat.lor S (fact (Nat.land q 7) i)) fun S => next S E)) (ts.getD (Nat.shiftRight q 4) .unknown)) (db.get c)) n

theorem follow_succ (db : Known) (n S E : ℕ) : follow db (n + 1) S E = digit 16384 E fun c E => match db.get c with
    | .clause C => (Constraint.clause C).violated S || digit 4096 E fun i E => force (factsAt C i) fun g => (Constraint.clause C).violated (Nat.lor S (fact g i)) &&
        force (Nat.lor S (fact (Nat.xor 7 g) i)) fun S => follow db n S E
    | .relation ts => digit 64 E fun q E => match ts.getD (Nat.shiftRight q 4) .unknown with
      | .unknown => false
      | .mk _ i j => force (bif Nat.beq (Nat.land q 8) 0 then i else j) fun i => (Constraint.relation ts).violated (Nat.lor S (fact (Nat.xor 7 (Nat.land q 7)) i)) &&
        (Nat.beq (Nat.land q 7) 7 || force (Nat.lor S (fact (Nat.land q 7) i)) fun S => follow db n S E) := by
  refine congrArg (digit 16384 E) (funext fun c => funext fun E => ?_)
  cases db.get c with
  | clause C => rfl
  | relation ts =>
    refine congrArg (digit 64 E) (funext fun q => funext fun E => ?_)
    cases ts.getD (Nat.shiftRight q 4) .unknown <;> rfl

theorem follow_sound {σ : ℕ → SignType} {db : Known} (hdb : db.Holds σ) : ∀ {n S E : ℕ}, follow db n S E = true → ¬ Valid σ S
  | 0, _, _, h => absurd h Bool.false_ne_true
  | n + 1, S, E, h => by
    intro hS
    simp only [follow_succ, digit, force_eq] at h
    have hc := db.get_holds (Nat.mod E 16384) hdb
    split at h
    · rename_i C hC
      rw [hC] at hc
      rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · refine hc fun i => ?_
        rw [← show C &&& S = C from Nat.eq_of_beq_eq_true h, Nat.testBit_and, hS i, Bool.and_false]
      · generalize Nat.mod (Nat.div E 16384) 4096 = i at h
        have hg := factsAt_lt C i
        generalize factsAt C i = g at h hg
        have e : Nat.xor 7 (Nat.xor 7 g) = g := by
          show 7 ^^^ (7 ^^^ g) = g
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        exact follow_sound hdb h.2 (valid_step hS hc (Nat.xor_lt_two_pow (n := 3) (by norm_num) hg) (by rw [e]; exact h.1))
    · rename_i ts hts
      rw [hts] at hc
      split at h
      · simp at h
      · rename_i i j _
        generalize (bif Nat.beq _ 0 then i else j) = i at h
        have hm : Nat.land (Nat.mod (Nat.div E 16384) 64) 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
        generalize Nat.land (Nat.mod (Nat.div E 16384) 64) 7 = m at h hm
        rw [Bool.and_eq_true, Bool.or_eq_true] at h
        have := valid_step hS hc hm h.1
        rcases h.2 with h | h
        · obtain rfl := Nat.eq_of_beq_eq_true h
          have := this i
          rw [show Nat.lor S (fact 7 i) = S ||| 7 <<< (32 + 3 * i) from rfl, Nat.testBit_or, Nat.testBit_shiftLeft, ← Nat.add_assoc, Nat.add_sub_cancel_left] at this
          cases atomSign' : σ i <;> rw [atomSign'] at this <;> simp [bit] at this <;> exact absurd this.2 (by decide)
        · exact follow_sound hdb h this

/-! ### The checker -/

/-- What is known from the start: the number 1 is positive, and the inner product of a cross product with itself is not negative. -/
def start (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => force (start K n) fun S => match Key.decode (atom K n) with
    | .one => Nat.lor S (fact 3 n)
    | .wedge a b c d => bif Nat.beq a c && Nat.beq b d then Nat.lor S (fact 1 n) else S
    | _ => S

/-- Checks the entries of a core. The state `S` is known to be true, and `n` constraints are known already. The label of the constraint number `n` is `n`. For the proof of a lemma
all bits that such labels use are set, so that they don't matter for `violated`, and the number of the lemma comes above them. -/
noncomputable def check (F : List Face) (K S : ℕ) : List ℕ → ℕ → Known → Bool :=
  List.rec (fun _ _ => false) fun E _ next n db => digit 4 E fun kind E => match kind with
    | 0 => evaluated ((readRelation E).terms F K) fun ts => insertThen (.relation ts) depth db n fun db => force (Nat.succ n) fun n => next n db
    | 1 => readLeaf E fun l E => digit 256 E fun m E => readClause m (Nat.lor S (label n)) E fun C _ =>
        l.applies F K C && insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => next n db
    | 3 => readFunctional E fun f E => digits3 E fun a b _ _ => match parallelState F K f a b with
      | none => false
      | some C => force (Nat.lor C (label n)) fun C => insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => next n db
    | _ => digit 256 E fun m E => digit 4096 E fun steps E => readClause m (Nat.lor S (label n)) E fun C E =>
        force (Nat.lor C (label (Nat.add (Nat.mul 65536 n) 65535))) (fun S => follow db steps S E) &&
        (Nat.beq m 0 || insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => next n db)

theorem check_cons (F : List Face) (K S E : ℕ) (es : List ℕ) (n : ℕ) (db : Known) : check F K S (E :: es) n db = digit 4 E fun kind E => match kind with
    | 0 => evaluated ((readRelation E).terms F K) fun ts => insertThen (.relation ts) depth db n fun db => force (Nat.succ n) fun n => check F K S es n db
    | 1 => readLeaf E fun l E => digit 256 E fun m E => readClause m (Nat.lor S (label n)) E fun C _ =>
        l.applies F K C && insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => check F K S es n db
    | 3 => readFunctional E fun f E => digits3 E fun a b _ _ => match parallelState F K f a b with
      | none => false
      | some C => force (Nat.lor C (label n)) fun C => insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => check F K S es n db
    | _ => digit 256 E fun m E => digit 4096 E fun steps E => readClause m (Nat.lor S (label n)) E fun C E =>
        force (Nat.lor C (label (Nat.add (Nat.mul 65536 n) 65535))) (fun S => follow db steps S E) &&
        (Nat.beq m 0 || insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => check F K S es n db) := by
  refine congrArg (digit 4 E) (funext fun kind => funext fun E => ?_)
  rfl

/-- A condition on a solid: none of these numbers has a sign in its set. Such a set is a number, with bit 0 for negative, 1 for zero and 2 for positive. -/
abbrev Condition := List (Key × ℕ)

def Condition.Holds (v : ℕ → ℝ³) (c : Condition) : Prop := ∀ a ∈ c, a.2.testBit (bit (SignType.sign (a.1.val v))) = false

/-- The condition as a state, if its numbers are atoms. -/
def Condition.state (K : ℕ) : Condition → Option ℕ
  | [] => some 0
  | (k, m) :: c => match find K [(1, k)], state K c with
    | some (1, i), some C => some (Nat.lor C (fact m i))
    | _, _ => none

/-- Checks a core for the solids that satisfy none of the exceptions. -/
noncomputable def checkExcept (F : List Face) (K S : ℕ) (es : List ℕ) : List Condition → ℕ → Known → Bool
  | [], n, db => check F K S es n db
  | c :: cs, n, db => match c.state K with
    | none => false
    | some C => force C fun C => insertThen (.clause C) depth db n fun db => force (Nat.succ n) fun n => checkExcept F K S es cs n db

theorem Condition.state_sound {v : ℕ → ℝ³} {K : ℕ} : ∀ {c : Condition} {C : ℕ}, c.state K = some C → Valid (atomSign v K) C → c.Holds v
  | [], _, _, _ => by simp [Condition.Holds]
  | (k, m) :: c, C, h, hC => by
    rw [Condition.state] at h
    split at h
    · rename_i i D hi hD
      obtain rfl := Option.some.inj h
      have split (b : ℕ) (h : (Nat.lor D (fact m i)).testBit b = false) : D.testBit b = false ∧ (fact m i).testBit b = false := by
        rwa [show Nat.lor D (fact m i) = D ||| fact m i from rfl, Nat.testBit_or, Bool.or_eq_false_iff] at h
      refine List.forall_mem_cons.2 ⟨?_, state_sound hD fun j => (split _ (hC j)).1⟩
      have h := (split _ (hC i)).2
      have e := find_sound (v := v) (r := k.val v) (by simp [AllNamed, Named]) hi
      rw [show SignType.pos = 1 from rfl, one_mul] at e
      rw [e]
      rwa [show fact m i = m <<< (32 + 3 * i) from rfl, Nat.testBit_shiftLeft, ← Nat.add_assoc, Nat.add_sub_cancel_left, decide_eq_true (Nat.le_add_right _ _), Bool.true_and] at h
    · simp at h

theorem start_sound (v : ℕ → ℝ³) (K : ℕ) : ∀ n, Valid (atomSign v K) (start K n)
  | 0 => fun _ => Nat.zero_testBit _
  | n + 1 => by
    have ih := start_sound v K n
    rw [start, force_eq]
    split
    · rename_i h
      exact valid_or ih (valid_put (by norm_num) (by rw [atomSign, h, Key.val, sign_one]; rfl))
    · rename_i a b c d h
      cases h' : Nat.beq a c && Nat.beq b d
      · exact ih
      · rw [Bool.and_eq_true] at h'
        obtain rfl := Nat.eq_of_beq_eq_true h'.1
        obtain rfl := Nat.eq_of_beq_eq_true h'.2
        refine valid_or ih (valid_put (by norm_num) ?_)
        rw [atomSign, h, Key.val]
        rcases (real_inner_self_nonneg (x := cross (v a) (v b))).eq_or_lt with h0 | h0
        · rw [← h0, sign_zero]; rfl
        · rw [sign_pos h0]; rfl
    · exact ih

theorem readClause_eq {α : Type} {k : ℕ → ℕ → α} : ∀ n C E, ∃ C' E', readClause n C E k = k C' E'
  | 0, C, E => ⟨C, E, rfl⟩
  | n + 1, C, E => by simp only [readClause_succ, digit, force_eq]; exact readClause_eq n _ _

theorem readPoints_eq {α : Type} : ∀ n E (k : List ℕ → ℕ → α), ∃ ps E', readPoints n E k = k ps E'
  | 0, E, k => ⟨[], E, rfl⟩
  | n + 1, E, k => by
    simp only [readPoints, digit, force_eq]
    obtain ⟨ps, E', h⟩ := readPoints_eq n (Nat.div E 8) fun ps E' => k (Nat.mod E 8 :: ps) E'
    exact ⟨_, E', h⟩

theorem readRelation_lt (E : ℕ) (f : Functional) (a b c : ℕ) (h : readRelation E = .triangle f a b c) : a < 8 ∧ b < 8 ∧ c < 8 := by
  simp only [readRelation, readFunctional, digits3, digit, force_eq] at h
  split at h
  · obtain ⟨-, rfl, rfl, rfl⟩ := Relation.triangle.inj h
    exact ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  · simp at h
  · simp at h

section
variable {F : List Face} {x N : ℕ → ℝ³} {K S : ℕ} {y : Fin 7 → ℝ³}

/-- **A checked core proves an inward motion**: if everything known at the start is true, and there is no inward motion, then the core derives a contradiction. -/
theorem check_sound (hS : Solid F x N) (hV : Valid (atomSign (vec x N) K) S) (G : H21.S0xFac F.length (vertices F) y) (hx : ∀ i : Fin 7, x i = y i)
    (hN : ∀ t : Fin F.length, N t = G.N t) (hy : Function.Injective y) (hb : Split.NoBetween y) (hno : ¬ HasInwardMotion (univ.image y)) :
    ∀ {es : List ℕ} {n : ℕ} {db : Known}, db.Holds (atomSign (vec x N) K) → check F K S es n db = true → False
  | [], _, _, _, h => by simp [check] at h
  | E :: es, n, db, hdb, h => by
    simp only [check_cons, digit, force_eq, evaluated_eq, insertThen_eq] at h
    split at h
    · exact check_sound hS hV G hx hN hy hb hno (db.insert_holds (Relation.terms_sound hS K _ (readRelation_lt _)) _ _ hdb) h
    · simp only [readLeaf, readFunctional, digits3, digit, force_eq] at h
      obtain ⟨ps, E', e⟩ := readPoints_eq _ _ _
      rw [e] at h
      obtain ⟨C, E'', e⟩ := readClause_eq _ _ _
      rw [e, Bool.and_eq_true] at h
      exact check_sound hS hV G hx hN hy hb hno (db.insert_holds (c := .clause C) (fun hC => hno (Leaf.applies_sound _ hS hC G hx hN hy hb h.1)) _ _ hdb) h.2
    · simp only [readFunctional, digits3, digit, force_eq] at h
      split at h
      · simp at h
      · rename_i C hC
        exact check_sound hS hV G hx hN hy hb hno (db.insert_holds (c := .clause (Nat.lor C (label n)))
          (fun h => parallelState_sound hS hC fun i => (Bool.or_eq_false_iff.1 ((Nat.testBit_or C (label n) _).symm.trans (h i))).1) _ _ hdb) h
    · generalize Nat.mod (Nat.div E 4) 256 = m at h
      cases hm : Nat.beq m 0
      · obtain ⟨C, E', e⟩ := readClause_eq _ _ _
        rw [e, hm, Bool.false_or, Bool.and_eq_true] at h
        exact check_sound hS hV G hx hN hy hb hno (db.insert_holds (c := .clause C) (fun hC => follow_sound hdb h.1 (valid_or hC (valid_label _ _))) _ _ hdb) h.2
      · obtain rfl := Nat.eq_of_beq_eq_true hm
        rw [readClause_zero, Bool.and_eq_true] at h
        exact follow_sound hdb h.1 (valid_or (valid_or hV (valid_label _ _)) (valid_label _ _))

theorem checkExcept_sound (hS : Solid F x N) (hV : Valid (atomSign (vec x N) K) S) (G : H21.S0xFac F.length (vertices F) y) (hx : ∀ i : Fin 7, x i = y i)
    (hN : ∀ t : Fin F.length, N t = G.N t) (hy : Function.Injective y) (hb : Split.NoBetween y) (hno : ¬ HasInwardMotion (univ.image y)) {es : List ℕ} :
    ∀ {cs : List Condition} {n : ℕ} {db : Known}, (∀ c ∈ cs, ¬ c.Holds (vec x N)) → db.Holds (atomSign (vec x N) K) → checkExcept F K S es cs n db = true → False
  | [], _, _, _, hdb, h => check_sound hS hV G hx hN hy hb hno hdb h
  | c :: cs, n, db, hc, hdb, h => by
    rw [checkExcept] at h
    split at h
    · simp at h
    · rename_i C hC
      rw [force_eq, insertThen_eq, force_eq] at h
      exact checkExcept_sound hS hV G hx hN hy hb hno (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
        (db.insert_holds (c := .clause C) (fun hV => hc c List.mem_cons_self (Condition.state_sound hC hV)) _ _ hdb) h

end

end Minimality.SignCore
