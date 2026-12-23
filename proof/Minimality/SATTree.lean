module

public import Mathlib.Tactic

@[expose] public section

/-!
# Balanced search trees for the route tables of the SAT certificate checkers

The kernel pays about 0.1 ms per entry of a linear `find?` with a `Prod` key.  `fastFind` looks a triple up in a
balanced tree with `Nat` keys, walked by the recursor.  `fastFind_eq` proves it equal to `find?` on the list, so the
tables keep their meaning.
-/

set_option autoImplicit false

namespace Minimality.SATTree

/-- A binary search tree with `Nat` keys. -/
inductive KT (α : Type) where
  | leaf
  | node (l : KT α) (k : Nat) (v : α) (r : KT α)

variable {α : Type}

/-- The entries in order. -/
def toList : KT α → List (Nat × α)
  | .leaf => []
  | .node l k v r => toList l ++ (k, v) :: toList r

/-- Compiled form of `look`. -/
def lookImpl : KT α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => bif Nat.beq x k then some v else bif Nat.ble x k then lookImpl l x else lookImpl r x

/-- Lookup, by the recursor (cheap for the kernel). -/
@[implemented_by lookImpl]
def look (t : KT α) (x : Nat) : Option α :=
  KT.rec (motive := fun _ => Option α) none
    (fun _ k v _ il ir => bif Nat.beq x k then some v else bif Nat.ble x k then il else ir) t

theorem look_eq (x : Nat) :
    ∀ (t : KT α), ((toList t).map Prod.fst).Pairwise (· < ·) →
      look t x = ((toList t).find? (fun p => Nat.beq p.1 x)).map Prod.snd
  | .leaf, _ => rfl
  | .node l k v r, h => by
    simp only [toList, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at h
    obtain ⟨hl, ⟨hkr, hr⟩, hlr⟩ := h
    have il := look_eq x l hl
    have ir := look_eq x r hr
    have e : look (KT.node l k v r) x = bif Nat.beq x k then some v else bif Nat.ble x k then look l x else look r x := rfl
    have nb : ∀ p : Nat × α, p.1 ≠ x → Nat.beq p.1 x = false := fun p hp => by
      rw [← Bool.not_eq_true]; intro h; exact hp (Nat.eq_of_beq_eq_true h)
    have lk : ∀ p ∈ toList l, p.1 < k := fun p hp =>
      hlr p.1 (List.mem_map_of_mem hp) k (List.mem_cons_self ..)
    have rk : ∀ p ∈ toList r, k < p.1 := fun p hp => hkr p.1 (List.mem_map_of_mem hp)
    rw [e, toList, List.find?_append]
    by_cases hx : x = k
    · subst hx
      have nl : (toList l).find? (fun p => Nat.beq p.1 x) = none := by
        rw [List.find?_eq_none]; intro p hp
        rw [nb p (Nat.ne_of_lt (lk p hp))]; exact Bool.false_ne_true
      have bk : Nat.beq x x = true := Nat.beq_refl x
      rw [nl, List.find?_cons_of_pos (by exact bk), bk]; rfl
    · have b0 : Nat.beq x k = false := by
        rw [← Bool.not_eq_true]; exact fun h => hx (Nat.eq_of_beq_eq_true h)
      have b1 : Nat.beq k x = false := nb (k, v) (Ne.symm hx)
      rw [b0, List.find?_cons_of_neg (by simp [b1])]
      by_cases hlt : x < k
      · have nr : (toList r).find? (fun p => Nat.beq p.1 x) = none := by
          rw [List.find?_eq_none]; intro p hp
          have := rk p hp
          rw [nb p (by omega)]; exact Bool.false_ne_true
        have ble : Nat.ble x k = true := Nat.ble_eq_true_of_le hlt.le
        rw [nr, Option.or_none, ble]; exact il
      · have nl : (toList l).find? (fun p => Nat.beq p.1 x) = none := by
          rw [List.find?_eq_none]; intro p hp
          have := lk p hp
          rw [nb p (by omega)]; exact Bool.false_ne_true
        have ble : Nat.ble x k = false := by
          rw [← Bool.not_eq_true]; intro h; exact hx (by have := Nat.le_of_ble_eq_true h; omega)
        rw [nl, Option.none_or, ble]; exact ir

/-- The `Nat` key of a triple with `b, c ≤ 20`. -/
def code (a b c : Nat) : Nat := a * 441 + b * 21 + c

/-- A table row with its `Nat` key. -/
def enc (r : (Nat × Nat × Nat) × α) : Nat × α := (code r.1.1 r.1.2.1 r.1.2.2, r.2)

/-- Lookup of a triple. -/
def fastFind (t : KT α) (a b c : Nat) : Option α :=
  bif Nat.ble b 20 && Nat.ble c 20 then look t (code a b c) else none

theorem fastFind_eq (L : List ((Nat × Nat × Nat) × α)) (t : KT α) (ht : toList t = L.map enc)
    (hs : ((toList t).map Prod.fst).IsChain (· < ·))
    (hb : L.all (fun r => Nat.ble r.1.2.1 20 && Nat.ble r.1.2.2 20) = true) (a b c : Nat) :
    fastFind t a b c = (L.find? fun r => r.1 == (a, b, c)).map Prod.snd := by
  have hb' : ∀ r ∈ L, r.1.2.1 ≤ 20 ∧ r.1.2.2 ≤ 20 := fun r hr => by
    have := List.all_eq_true.mp hb r hr
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  unfold fastFind
  cases hg : Nat.ble b 20 && Nat.ble c 20
  · have : L.find? (fun r => r.1 == (a, b, c)) = none := by
      rw [List.find?_eq_none]; intro r hr h
      have e : r.1 = (a, b, c) := by simpa using h
      have := hb' r hr
      rw [e] at this
      simp [Nat.ble_eq_true_of_le this.1, Nat.ble_eq_true_of_le this.2] at hg
    rw [this]; rfl
  · simp only [Bool.and_eq_true] at hg
    have gb := Nat.le_of_ble_eq_true hg.1
    have gc := Nat.le_of_ble_eq_true hg.2
    rw [Bool.cond_true, look_eq _ t (List.IsChain.pairwise hs), ht, List.find?_map, Option.map_map]
    have : L.find? ((fun p => Nat.beq p.1 (code a b c)) ∘ enc) = L.find? (fun r => r.1 == (a, b, c)) := by
      apply List.find?_congr
      intro r hr
      have h := hb' r hr
      obtain ⟨⟨a', b', c'⟩, v⟩ := r
      simp only [Function.comp, enc] at h ⊢
      rw [Bool.eq_iff_iff]
      constructor
      · intro e
        have e := Nat.eq_of_beq_eq_true e
        unfold code at e
        have : a' = a ∧ b' = b ∧ c' = c := by omega
        simp [this.1, this.2.1, this.2.2]
      · intro e
        simp only [beq_iff_eq, Prod.mk.injEq] at e
        rw [e.1, e.2.1, e.2.2]
        exact Nat.beq_refl _
    rw [this]; rfl

/-! ### Loops over increasing indices

The checkers of the rule rows looped over all of `range k` and tested `a < b` inside; looping over the larger indices
only is the same list. -/

theorem flatMap_range_above {β : Type} (a : Nat) (f : Nat → List β) (k : Nat) :
    ((List.range k).flatMap fun b => if a < b then f b else []) = (List.range' (a + 1) (k - (a + 1))).flatMap f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    by_cases h : a < k
    · have e : k + 1 - (a + 1) = (k - (a + 1)) + 1 := by omega
      have e' : a + 1 + (k - (a + 1)) = k := by omega
      rw [e, List.range'_1_concat, List.flatMap_append, e']
      simp [h]
    · have e : k + 1 - (a + 1) = 0 := by omega
      have e' : k - (a + 1) = 0 := by omega
      simp [e, e', h]

theorem flatMap_ite {β : Type} (p : Prop) [Decidable p] (l : List Nat) (f : Nat → List β) :
    (l.flatMap fun x => if p then f x else []) = if p then l.flatMap f else [] := by
  split <;> simp

theorem all_range_above (a : Nat) (f : Nat → Bool) (k : Nat) :
    ((List.range k).all fun b => !decide (a < b) || f b) = (List.range' (a + 1) (k - (a + 1))).all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, List.mem_range'_1, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h x hx
    rcases h x (by omega) with h' | h'
    · exact absurd (show a < x by omega) h'
    · exact h'
  · intro h x hx
    by_cases hax : a < x
    · exact Or.inr (h x (by omega))
    · exact Or.inl hax

theorem all_or_const (c : Bool) (l : List Nat) (f : Nat → Bool) : (l.all fun x => c || f x) = (c || l.all f) := by
  cases c <;> simp

end Minimality.SATTree
