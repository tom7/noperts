module

public import Minimality.Type29.PairFast
public import Minimality.PSVC

@[expose] public section

/-!
# Sets of orders as bit masks, for the type-29 checks over all orders

`ordT n` lists, for each pair `(i, j)` of points of `Fin n`, the set of Lehmer indices of the
orders which put `i` before `j` (the tables are checked, each from the one below it).  Every
exclusion, rim clause and GRAM test of an order is then an `and` / `or` of these sets, and a
statement about all orders is one comparison of masks, with no enumeration.
-/

set_option autoImplicit false

namespace Minimality.PL29

open Minimality.PSVC Minimality.SVC

/-! ### Orders as lists of naturals -/

private def lehmerN : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.countP fun y => decide (y < x)) * fact xs.length + lehmerN xs

private theorem lehmerN_lt (L : List ℕ) : lehmerN L < fact L.length := by
  induction L with
  | nil => simp [lehmerN, fact]
  | cons a L ih =>
    have h := List.countP_le_length (p := fun y => decide (y < a)) (l := L)
    have h2 := Nat.mul_le_mul_right (fact L.length) h
    rw [lehmerN, List.length_cons, fact, Nat.add_mul, Nat.one_mul]
    omega

private theorem lehmerN_map (f : ℕ → ℕ) (L : List ℕ)
    (hf : ∀ x ∈ L, ∀ y ∈ L, (f x < f y ↔ x < y)) : lehmerN (L.map f) = lehmerN L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hc : (L.map f).countP (fun y => decide (y < f a)) = L.countP fun y => decide (y < a) := by
      rw [List.countP_map]
      refine List.countP_congr fun y hy => ?_
      simp [hf y (List.mem_cons_of_mem _ hy) a (by simp)]
    rw [List.map_cons, lehmerN, lehmerN, hc, List.length_map,
      ih fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

private theorem idxOf_map (f : ℕ → ℕ) (L : List ℕ) (i : ℕ)
    (hf : ∀ x ∈ L, f x = f i → x = i) : (L.map f).idxOf (f i) = L.idxOf i := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons,
      ih fun x hx => hf x (List.mem_cons_of_mem _ hx)]
    by_cases h : a = i
    · simp [h]
    · have : f a ≠ f i := fun e => h (hf a (by simp) e)
      rw [beq_false_of_ne h, beq_false_of_ne this]

def ordDn (a x : ℕ) : ℕ := bif Nat.blt a x then Nat.sub x 1 else x

private theorem dn_eq (a x : ℕ) : ordDn a x = if a < x then x - 1 else x := by
  unfold ordDn
  by_cases h : a < x
  · rw [Nat.blt_eq.mpr h, ite_eq_left h]; rfl
  · have : Nat.blt a x = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [this, ite_eq_right h]; rfl

/-! ### The tables -/

def onesN (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

private theorem onesN_bit (n k : ℕ) : (onesN n).testBit k = true ↔ k < n := by
  change ((1 <<< n) - 1).testBit k = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/-- The entry `(i, j)` of the table over `n + 1` points, from the table `T` over `n` points:
the orders beginning with `a` form the `a`-th block of `n!` indices. -/
def stepT (n : ℕ) (T : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc a => Nat.lor acc (Nat.shiftLeft
    (bif Nat.beq a i then (bif Nat.beq j i then 0 else onesN (fact n))
     else bif Nat.beq a j then 0 else T (ordDn a i) (ordDn a j))
    (Nat.mul a (fact n)))) 0

private structure TabOK (n : ℕ) (T : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ i j, i < n → j < n → ∀ k, (T i j).testBit k = true → k < fact n
  before : ∀ i j, i < n → j < n → ∀ L : List ℕ, L.Perm (List.range n) →
    (T i j).testBit (lehmerN L) = true → L.idxOf i < L.idxOf j

private theorem stepT_bit (n : ℕ) (T : ℕ → ℕ → ℕ) (i j k : ℕ) :
    (stepT n T i j).testBit k = true ↔ ∃ a < n + 1, a * fact n ≤ k ∧
      (bif Nat.beq a i then (bif Nat.beq j i then 0 else onesN (fact n))
        else bif Nat.beq a j then 0 else T (ordDn a i) (ordDn a j)).testBit (k - a * fact n) = true := by
  have fold : ∀ (g : ℕ → ℕ) (l : List ℕ) (acc : ℕ),
      (l.foldl (fun acc b => Nat.lor acc (g b)) acc).testBit k = true ↔
        acc.testBit k = true ∨ ∃ b ∈ l, (g b).testBit k = true := by
    intro g l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      change (acc ||| g a).testBit k = true ∨ _ ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true]
      simp [or_assoc]
  rw [stepT, fold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  change (Nat.shiftLeft _ (a * fact n)).testBit k = true ↔ _
  change (_ <<< (a * fact n)).testBit k = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]

private theorem step_ok {n : ℕ} {T : ℕ → ℕ → ℕ} (h : TabOK n T) : TabOK (n + 1) (stepT n T) := by
  have dn_lt : ∀ a i, a < n + 1 → i < n + 1 → i ≠ a → ordDn a i < n := by
    intro a i ha hi hne
    rw [dn_eq]; split <;> omega
  have block : ∀ i j a, i < n + 1 → j < n + 1 → a < n + 1 → ∀ k,
      (bif Nat.beq a i then (bif Nat.beq j i then 0 else onesN (fact n))
        else bif Nat.beq a j then 0 else T (ordDn a i) (ordDn a j)).testBit k = true → k < fact n := by
    intro i j a hi hj ha k hk
    cases hai : Nat.beq a i with
    | true =>
      rw [hai, Bool.cond_true] at hk
      cases hji : Nat.beq j i with
      | true => rw [hji] at hk; simp at hk
      | false => rw [hji, Bool.cond_false, onesN_bit] at hk; exact hk
    | false =>
      rw [hai, Bool.cond_false] at hk
      cases haj : Nat.beq a j with
      | true => rw [haj] at hk; simp at hk
      | false =>
        rw [haj, Bool.cond_false] at hk
        have h1 : i ≠ a := fun e => Nat.ne_of_beq_eq_false hai e.symm
        have h2 : j ≠ a := fun e => Nat.ne_of_beq_eq_false haj e.symm
        exact h.lt _ _ (dn_lt a i ha hi h1) (dn_lt a j ha hj h2) k hk
  constructor
  · intro i j hi hj k hk
    obtain ⟨a, ha, hle, hb⟩ := (stepT_bit _ _ _ _ _).mp hk
    have := block i j a hi hj ha _ hb
    have h2 := Nat.mul_le_mul_right (fact n) (Nat.le_of_lt_succ ha)
    rw [fact, Nat.add_mul, Nat.one_mul]
    omega
  · intro i j hi hj L hL hk
    have hlen : L.length = n + 1 := by rw [hL.length_eq, List.length_range]
    have hnd : L.Nodup := hL.nodup_iff.mpr List.nodup_range
    cases L with
    | nil => simp at hlen
    | cons c L =>
      have hlen' : L.length = n := by simpa using hlen
      have hc : c < n + 1 := List.mem_range.mp (hL.subset (by simp))
      obtain ⟨hcL, hndL⟩ := List.nodup_cons.mp hnd
      have hmem : ∀ x ∈ L, x < n + 1 ∧ x ≠ c := fun x hx =>
        ⟨List.mem_range.mp (hL.subset (List.mem_cons_of_mem _ hx)), fun e => hcL (e ▸ hx)⟩
      have hcnt : L.countP (fun y => decide (y < c)) = c := by
        have h1 : (c :: L).countP (fun y => decide (y < c)) = c := by
          rw [hL.countP_eq]
          have : ∀ m, (List.range m).countP (fun y => decide (y < c)) = min c m := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
              by_cases hm : m < c <;> simp [hm] <;> omega
          rw [this]; omega
        simpa [List.countP_cons] using h1
      rw [lehmerN, hcnt, hlen'] at hk
      have hlt : lehmerN L < fact n := hlen' ▸ lehmerN_lt L
      obtain ⟨a, ha, hle, hb⟩ := (stepT_bit _ _ _ _ _).mp hk
      have hbl := block i j a hi hj ha _ hb
      have hac : a = c := by
        rcases Nat.lt_trichotomy a c with h' | h' | h'
        · have h2 := Nat.mul_le_mul_right (fact n) (Nat.succ_le_of_lt h')
          rw [Nat.succ_mul] at h2
          omega
        · exact h'
        · have h2 := Nat.mul_le_mul_right (fact n) (Nat.succ_le_of_lt h')
          rw [Nat.succ_mul] at h2
          omega
      subst hac
      rw [Nat.add_sub_cancel_left] at hb
      cases hai : Nat.beq a i with
      | true =>
        have hia : a = i := Nat.eq_of_beq_eq_true hai
        rw [hai, Bool.cond_true] at hb
        cases hji : Nat.beq j i with
        | true => rw [hji] at hb; simp at hb
        | false =>
          have hja : a ≠ j := fun e => Nat.ne_of_beq_eq_false hji (e ▸ hia)
          subst hia
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hja]
          exact Nat.succ_pos _
      | false =>
        rw [hai, Bool.cond_false] at hb
        cases haj : Nat.beq a j with
        | true => rw [haj] at hb; simp at hb
        | false =>
          rw [haj, Bool.cond_false] at hb
          have h1 : a ≠ i := Nat.ne_of_beq_eq_false hai
          have h2 : a ≠ j := Nat.ne_of_beq_eq_false haj
          have mono : ∀ x ∈ L, ∀ y ∈ L, (ordDn a x < ordDn a y ↔ x < y) := by
            intro x hx y hy
            have := (hmem x hx).2
            have := (hmem y hy).2
            rw [dn_eq, dn_eq]; split <;> split <;> omega
          have inj : ∀ z, z ≠ a → ∀ x ∈ L, ordDn a x = ordDn a z → x = z := by
            intro z hz x hx e
            have := (hmem x hx).2
            rw [dn_eq, dn_eq] at e; split at e <;> split at e <;> omega
          have hperm : (L.map (ordDn a)).Perm (List.range n) := by
            have hn2 : (L.map (ordDn a)).Nodup := by
              refine List.Nodup.map_on (fun x hx y hy e => ?_) hndL
              exact inj y (hmem y hy).2 x hx e
            refine (hn2.subperm fun y hy => ?_).perm_of_length_le (by simp [hlen'])
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact List.mem_range.mpr (dn_lt a x ha (hmem x hx).1 (hmem x hx).2)
          have := h.before _ _ (dn_lt a i ha hi (Ne.symm h1)) (dn_lt a j ha hj (Ne.symm h2)) _ hperm
            (by rw [lehmerN_map _ _ mono]; exact hb)
          rw [idxOf_map _ _ _ (inj i (Ne.symm h1)), idxOf_map _ _ _ (inj j (Ne.symm h2))] at this
          rw [List.idxOf_cons_ne _ h1, List.idxOf_cons_ne _ h2]
          exact Nat.succ_lt_succ this

/-- The entry `(i, j)` of a table stored row by row. -/
def lookT (t : List ℕ) (n i j : ℕ) : ℕ := t.getD (Nat.add (Nat.mul i n) j) 0

def tabStep (n : ℕ) (A B : List ℕ) : Bool :=
  (List.range (n + 1)).all fun i => (List.range (n + 1)).all fun j =>
    Nat.beq (stepT n (lookT A n) i j) (lookT B (n + 1) i j)

private theorem tab_next {n : ℕ} {A B : List ℕ} (h : TabOK n (lookT A n))
    (e : tabStep n A B = true) : TabOK (n + 1) (lookT B (n + 1)) := by
  have h' := step_ok h
  have eq : ∀ i j, i < n + 1 → j < n + 1 → stepT n (lookT A n) i j = lookT B (n + 1) i j := by
    intro i j hi hj
    exact Nat.eq_of_beq_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp e i (List.mem_range.mpr hi)) j
        (List.mem_range.mpr hj))
  exact ⟨fun i j hi hj k hk => h'.lt i j hi hj k (eq i j hi hj ▸ hk),
    fun i j hi hj L hL hk => h'.before i j hi hj L hL (eq i j hi hj ▸ hk)⟩

def ordT1 : List Nat :=
  [0]

def ordT2 : List Nat :=
  [0,
   0x1,
   0x2,
   0]

def ordT3 : List Nat :=
  [0,
   0x13,
   0x7,
   0x2c,
   0,
   0xd,
   0x38,
   0x32,
   0]

def ordT4 : List Nat :=
  [0,
   0x4d303f,
   0x1c04ff,
   0x71ff,
   0xb2cfc0,
   0,
   0x340fd3,
   0xdfc7,
   0xe3fb00,
   0xcbf02c,
   0,
   0x3f34d,
   0xff8e00,
   0xff2038,
   0xfc0cb2,
   0]

def ordT5 : List Nat :=
  [0,
   0x4d303f4d303f4d303f000000ffffff,
   0x1c04ff1c04ff0000004d303fffffff,
   0x71ff0000001c04ff1c04ffffffff,
   0x71ff0071ff0071ffffffff,
   0xb2cfc0b2cfc0b2cfc0ffffff000000,
   0,
   0x340fd3340fd3000000ffffff4d303f,
   0xdfc7000000340fd3ffffff1c04ff,
   0xdfc700dfc7ffffff0071ff,
   0xe3fb00e3fb00ffffffb2cfc0000000,
   0xcbf02ccbf02cffffff000000b2cfc0,
   0,
   0x3f34d000000ffffff340fd3340fd3,
   0x3f34dffffff00dfc700dfc7,
   0xff8e00ffffffe3fb00e3fb00000000,
   0xff2038ffffffcbf02c000000e3fb00,
   0xfc0cb2ffffff000000cbf02ccbf02c,
   0,
   0xffffff03f34d03f34d03f34d,
   0xffffffff8e00ff8e00ff8e00000000,
   0xffffffff2038ff2038000000ff8e00,
   0xfffffffc0cb2000000ff2038ff2038,
   0xffffff000000fc0cb2fc0cb2fc0cb2,
   0]

def ordT6 : List Nat :=
  [0,
   0x4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff,
   0x1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff,
   0x71ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff,
   0x71ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff,
   0x71ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff,
   0xb2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000,
   0,
   0x340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff,
   0xdfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff,
   0xdfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff,
   0xdfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff,
   0xe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000,
   0xcbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000,
   0,
   0x3f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f,
   0x3f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff,
   0x3f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff,
   0xff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000,
   0xff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000,
   0xfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0,
   0,
   0xffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3,
   0xffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7,
   0xffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000,
   0xffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000,
   0xfffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00,
   0xffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02c,
   0,
   0xffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d,
   0xffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000,
   0xffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000,
   0xfffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00,
   0xffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038,
   0xffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2,
   0]

def ordT7 : List Nat :=
  [0,
   0x4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0x1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0x71ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0x71ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0x71ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0x71ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   0xb2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff4d303f4d303f4d303f000000ffffff000000000000000000000000000000ffffffffffffffffffffffffffffff,
   0xdfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffff0000000000000000000000000000004d303f4d303f4d303f000000ffffffffffffffffffffffffffffffffffff,
   0xdfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0000000000000000000000000000001c04ff1c04ff0000004d303fffffff1c04ff1c04ff0000004d303fffffffffffffffffffffffffffffffffffff,
   0xdfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff0000000000000000000000000000000071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffff0071ff0000001c04ff1c04ffffffffffffffffffffffffffffffffffffff,
   0xdfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff00000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff00000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff00000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffff0000000071ff0071ff0071ffffffffffffffffffffffffffffffffffffff,
   0xe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000b2cfc0b2cfc0b2cfc0ffffff000000ffffffffffffffffffffffffffffff000000000000000000000000000000,
   0,
   0x3f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f000000000000000000000000000000ffffffffffffffffffffffffffffff4d303f4d303f4d303f000000ffffff,
   0x3f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff00000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff000000000000000000000000000000340fd3340fd3000000ffffff4d303fffffffffffffffffffffffffffffff1c04ff1c04ff0000004d303fffffff,
   0x3f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff00000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ffffffffffffffffffffffffffffffff0071ff0000001c04ff1c04ffffffff,
   0x3f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff00000000000000000000000000000000000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ffffffffffffffffffffffffffffffff0000000071ff0071ff0071ffffffff,
   0xff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000ffffffffffffffffffffffffffffffb2cfc0b2cfc0b2cfc0ffffff000000000000000000000000000000000000,
   0xfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0ffffffffffffffffffffffffffffff000000000000000000000000000000b2cfc0b2cfc0b2cfc0ffffff000000,
   0,
   0xffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000000000000000000000000000ffffffffffffffffffffffffffffff340fd3340fd3000000ffffff4d303f340fd3340fd3000000ffffff4d303f,
   0xffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff00000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff00000003f34dffffff00dfc700dfc700000000000000000000000000000003f34d000000ffffff340fd3340fd3ffffffffffffffffffffffffffffff00dfc7000000340fd3ffffff1c04ff00dfc7000000340fd3ffffff1c04ff,
   0xffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7000000000000000000000000000000000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff00000000000000000000000000000000000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7ffffffffffffffffffffffffffffff00000000dfc700dfc7ffffff0071ff00000000dfc700dfc7ffffff0071ff,
   0xffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ffffffffffffffffffffffffffffffe3fb00e3fb00ffffffb2cfc0000000e3fb00e3fb00ffffffb2cfc0000000000000000000000000000000000000,
   0xfffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00fffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00ffffffffffffffffffffffffffffffcbf02ccbf02cffffff000000b2cfc0000000000000000000000000000000e3fb00e3fb00ffffffb2cfc0000000,
   0xffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffffffffffffffffffffffffffff000000000000000000000000000000cbf02ccbf02cffffff000000b2cfc0cbf02ccbf02cffffff000000b2cfc0,
   0,
   0xffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff03f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd303f34d000000ffffff340fd3340fd3,
   0xffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7000000000000000000000000000000000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7000000000000000000000000000000000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7000000000000000000000000000000000000ffffff03f34d03f34d03f34dffffffffffffffffffffffffffffff00000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc700000003f34dffffff00dfc700dfc7,
   0xffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000ff8e00ffffffe3fb00e3fb00000000000000000000000000000000000000,
   0xfffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00fffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000ffffffff2038ff2038000000ff8e00ffffffffffffffffffffffffffffffff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00000000000000000000000000000000ff8e00ffffffe3fb00e3fb00000000,
   0xffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00fffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00fffffffc0cb2000000ff2038ff2038fffffffffffffffffffffffffffffffc0cb2ffffff000000cbf02ccbf02c000000000000000000000000000000ff2038ffffffcbf02c000000e3fb00ff2038ffffffcbf02c000000e3fb00,
   0xffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000fc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02cfc0cb2ffffff000000cbf02ccbf02c,
   0,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000000000000000000000000000ffffffffffffffffffffffffffffff000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d000000ffffff03f34d03f34d03f34d,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000ffffffff8e00ff8e00ff8e00000000000000000000000000000000000000,
   0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00fffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00fffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000ffffffffffffffffffffffffffffffffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00000000000000000000000000000000ffffffff8e00ff8e00ff8e00000000,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038ffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00fffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00fffffffffffffffffffffffffffffffffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038000000000000000000000000000000ffffffff2038ff2038000000ff8e00ffffffff2038ff2038000000ff8e00,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038ffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038ffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038ffffffffffffffffffffffffffffffffffff000000fc0cb2fc0cb2fc0cb2000000000000000000000000000000fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038fffffffc0cb2000000ff2038ff2038,
   0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffffffffffffffffffffffffffff000000000000000000000000000000ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2ffffff000000fc0cb2fc0cb2fc0cb2,
   0]

private theorem ordT0_ok : TabOK 0 (lookT [] 0) :=
  ⟨fun i _ hi => absurd hi (by omega), fun i _ hi => absurd hi (by omega)⟩
private theorem ordT1_ok : TabOK 1 (lookT ordT1 1) := tab_next ordT0_ok (by decide +kernel)
private theorem ordT2_ok : TabOK 2 (lookT ordT2 2) := tab_next ordT1_ok (by decide +kernel)
private theorem ordT3_ok : TabOK 3 (lookT ordT3 3) := tab_next ordT2_ok (by decide +kernel)
private theorem ordT4_ok : TabOK 4 (lookT ordT4 4) := tab_next ordT3_ok (by decide +kernel)
private theorem ordT5_ok : TabOK 5 (lookT ordT5 5) := tab_next ordT4_ok (by decide +kernel)
private theorem ordT6_ok : TabOK 6 (lookT ordT6 6) := tab_next ordT5_ok (by decide +kernel)
private theorem ordT7_ok : TabOK 7 (lookT ordT7 7) := tab_next ordT6_ok (by decide +kernel)

/-! ### Atoms over `Fin p` -/

/-- `A i j` holds only indices of orders which put `i` before `j`. -/
def AtomOK (p : ℕ) (A : Fin p → Fin p → ℕ) : Prop :=
  ∀ L : List (Fin p), L.Perm (List.finRange p) → ∀ i j,
    (A i j).testBit (lehmerAux L) = true → rk L i < rk L j

def atomT (p : ℕ) (t : List ℕ) (i j : Fin p) : ℕ := lookT t p i.val j.val

private theorem lehmer_val {p : ℕ} (L : List (Fin p)) : lehmerAux L = lehmerN (L.map Fin.val) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hc : ∀ (acc : ℕ), L.foldl (fun acc y => if y < a then acc + 1 else acc) acc =
        acc + (L.map Fin.val).countP fun y => decide (y < a.val) := by
      clear ih
      induction L with
      | nil => simp
      | cons b L ih =>
        intro acc
        rw [List.foldl_cons, ih, List.map_cons, List.countP_cons]
        by_cases h : b < a
        · have : b.val < a.val := h
          simp [h, this]; omega
        · have : ¬ b.val < a.val := h
          simp [h, this]
    rw [lehmerAux, List.map_cons, lehmerN, List.length_map]
    rw [hc, Nat.zero_add, ih]

private theorem atom_of_tab {p : ℕ} {t : List ℕ} (h : TabOK p (lookT t p)) : AtomOK p (atomT p t) := by
  intro L hL i j hb
  rw [lehmer_val] at hb
  have hP : (L.map Fin.val).Perm (List.range p) := by
    rw [← List.map_coe_finRange_eq_range]
    exact hL.map _
  have := h.before i.val j.val i.isLt j.isLt _ hP hb
  have e : ∀ k : Fin p, (L.map Fin.val).idxOf k.val = L.idxOf k := by
    intro k
    clear this hb hP hL
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
      by_cases hak : a = k
      · simp [hak]
      · have : a.val ≠ k.val := fun e => hak (Fin.ext e)
        rw [beq_false_of_ne hak, beq_false_of_ne this]
  rw [e, e] at this
  exact this

theorem atomOK5 : AtomOK 5 (atomT 5 ordT5) := atom_of_tab ordT5_ok
theorem atomOK6 : AtomOK 6 (atomT 6 ordT6) := atom_of_tab ordT6_ok
theorem atomOK7 : AtomOK 7 (atomT 7 ordT7) := atom_of_tab ordT7_ok

/-! ### Sets of orders -/

/-- All orders in the mask `m` lie in `S`. -/
def subM (m S : ℕ) : Bool := Nat.beq (Nat.land m S) m

private theorem subM_bit {m S k : ℕ} (h : subM m S = true) (hk : m.testBit k = true) :
    S.testBit k = true := by
  have e : m &&& S = m := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hk
  exact hk.2

def fullS (p : ℕ) : ℕ := onesN (fact p)

def orM : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orM l)

def andM (p : ℕ) : List ℕ → ℕ
  | [] => fullS p
  | a :: l => Nat.land a (andM p l)

private theorem orM_bit (l : List ℕ) (k : ℕ) :
    (orM l).testBit k = true ↔ ∃ a ∈ l, a.testBit k = true := by
  induction l with
  | nil => simp [orM]
  | cons a l ih =>
    change (a ||| orM l).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp

private theorem andM_bit {p : ℕ} (l : List ℕ) (k : ℕ) (h : (andM p l).testBit k = true) :
    ∀ a ∈ l, a.testBit k = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (a &&& andM p l).testBit k = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

section Sets

variable {p : ℕ} (A : Fin p → Fin p → ℕ)

def orS (l : List (Fin p × Fin p)) : ℕ := orM (l.map fun ij => A ij.1 ij.2)

def andS (l : List (Fin p × Fin p)) : ℕ := andM p (l.map fun ij => A ij.1 ij.2)

def sepS (s : Fin p → SignType) : ℕ :=
  bif (List.finRange p).any (fun i => decide (s i = 1)) then
    andS A ((List.finRange p).flatMap fun i => (List.finRange p).filterMap fun j =>
      bif decide (s i = 1) && decide (s j = -1) then some (j, i) else none)
  else 0

def negS (E : List (List (Fin p × Fin p))) : ℕ :=
  orM (E.map fun d => bif d.isEmpty then 0 else andS A d)

def posS (E : List (List (Fin p × Fin p))) : ℕ :=
  orM (E.map fun d => bif d.isEmpty then 0 else andS A (d.map Prod.swap))

def exclS (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (E : List (List (Fin p × Fin p))) : ℕ :=
  Nat.lor (orS A forced)
    (Nat.lor (orM (deps.map fun s => Nat.lor (sepS A s) (sepS A fun i => -s i))) (negS A E))

def rimS {m : ℕ} (ρ : Rim m p) : ℕ :=
  andM p ((List.range ρ.k).flatMap fun (a : ℕ) => (List.range' (a + 1) (ρ.k - (a + 1))).flatMap fun (b : ℕ) =>
    (List.range' (b + 1) (ρ.k - (b + 1))).flatMap fun (c : ℕ) =>
      (List.range' (c + 1) (ρ.k - (c + 1))).flatMap fun (d : ℕ) =>
        [orS A [(ρ.c a, ρ.c b), (ρ.c c, ρ.c b), (ρ.c a, ρ.c d), (ρ.c c, ρ.c d)],
         orS A [(ρ.c b, ρ.c a), (ρ.c d, ρ.c a), (ρ.c b, ρ.c c), (ρ.c d, ρ.c c)]])

/-- The partners `L` of the order `M` for which `gramBad E1 E2 L M` holds. -/
def gramS (E1 E2 : List (List (Fin p × Fin p))) (M : List (Fin p)) : ℕ :=
  Nat.land (bif E1.any (evPos M) then fullS p else posS A E2)
    (bif E1.any (evNeg M) then fullS p else negS A E2)

/-- The orders listed in `B` (each a list of all points). -/
def memB (B : List (List (Fin p))) : ℕ := orM (B.map fun M => andS A (M.zip M.tail))

variable {A} {L : List (Fin p)}

private theorem orS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {l : List (Fin p × Fin p)} (h : (orS A l).testBit (lehmerAux L) = true) :
    ∃ ij ∈ l, rk L ij.1 < rk L ij.2 := by
  obtain ⟨a, ha, hb⟩ := (orM_bit _ _).mp h
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp ha
  exact ⟨ij, hij, hA L hL _ _ hb⟩

private theorem andS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {l : List (Fin p × Fin p)} (h : (andS A l).testBit (lehmerAux L) = true) :
    ∀ ij ∈ l, rk L ij.1 < rk L ij.2 := fun ij hij =>
  hA L hL _ _ (andM_bit _ _ h _ (List.mem_map.mpr ⟨ij, hij, rfl⟩))

private theorem sepS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {s : Fin p → SignType} (h : (sepS A s).testBit (lehmerAux L) = true) : sepR s L = true := by
  unfold sepS at h
  unfold sepR
  cases hc : (List.finRange p).any (fun i => decide (s i = 1)) with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc, Bool.cond_true] at h
    have H := andS_sound hA hL h
    simp only [Bool.true_and, List.all_eq_true, List.mem_finRange, true_implies]
    intro i j
    cases hij : (decide (s i = 1) && decide (s j = -1)) with
    | false => rfl
    | true =>
      rw [Bool.not_true, Bool.false_or, Nat.blt_eq]
      exact H (j, i) (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
        List.mem_filterMap.mpr ⟨j, List.mem_finRange _, by rw [hij]; rfl⟩⟩)

private theorem negS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {E : List (List (Fin p × Fin p))} (h : (negS A E).testBit (lehmerAux L) = true) :
    E.any (evNeg L) = true := by
  obtain ⟨a, ha, hb⟩ := (orM_bit _ _).mp h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  cases he : d.isEmpty with
  | true => rw [he] at hb; simp at hb
  | false =>
    rw [he, Bool.cond_false] at hb
    simp only [evNeg, he, Bool.not_false, Bool.true_and, List.all_eq_true, Nat.blt_eq]
    exact andS_sound hA hL hb

private theorem posS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {E : List (List (Fin p × Fin p))} (h : (posS A E).testBit (lehmerAux L) = true) :
    E.any (evPos L) = true := by
  obtain ⟨a, ha, hb⟩ := (orM_bit _ _).mp h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  cases he : d.isEmpty with
  | true => rw [he] at hb; simp at hb
  | false =>
    rw [he, Bool.cond_false] at hb
    simp only [evPos, he, Bool.not_false, Bool.true_and, List.all_eq_true, Nat.blt_eq]
    intro ij hij
    exact andS_sound hA hL hb ij.swap (List.mem_map_of_mem hij)

private theorem exclS_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {forced : List (Fin p × Fin p)} {deps : List (Fin p → SignType)}
    {E : List (List (Fin p × Fin p))} (h : (exclS A forced deps E).testBit (lehmerAux L) = true) :
    exclOK forced deps E L = true := by
  change (orS A forced ||| (orM _ ||| negS A E)).testBit _ = true at h
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h
  unfold exclOK
  rw [Bool.or_eq_true, Bool.or_eq_true]
  rcases h with h | h | h
  · obtain ⟨ij, hij, hlt⟩ := orS_sound hA hL h
    exact Or.inl (Or.inl (List.any_eq_true.mpr ⟨ij, hij, Nat.blt_eq.mpr hlt⟩))
  · obtain ⟨a, ha, hb⟩ := (orM_bit _ _).mp h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    change (sepS A s ||| sepS A fun i => -s i).testBit _ = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    refine Or.inl (Or.inr (List.any_eq_true.mpr ⟨s, hs, ?_⟩))
    rw [Bool.or_eq_true]
    exact hb.imp (sepS_sound hA hL) (sepS_sound hA hL)
  · exact Or.inr (negS_sound hA hL h)

private theorem rimS_sound {m : ℕ} (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {ρ : Rim m p} (h : (rimS A ρ).testBit (lehmerAux L) = true) : rimOK ρ L = true := by
  have H := andM_bit _ _ h
  unfold rimOK
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb =>
    List.all_eq_true.mpr fun c hc => List.all_eq_true.mpr fun d hd => ?_
  have mem : ∀ x ∈ [orS A [(ρ.c a, ρ.c b), (ρ.c c, ρ.c b), (ρ.c a, ρ.c d), (ρ.c c, ρ.c d)],
      orS A [(ρ.c b, ρ.c a), (ρ.c d, ρ.c a), (ρ.c b, ρ.c c), (ρ.c d, ρ.c c)]],
      x.testBit (lehmerAux L) = true := fun x hx =>
    H x (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
      List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨d, hd, hx⟩⟩⟩⟩)
  have clause : ∀ v1 v2 q1 q2 : Fin p,
      (orS A [(q1, v1), (q2, v1), (q1, v2), (q2, v2)]).testBit (lehmerAux L) = true →
        clauseOK L v1 v2 q1 q2 = true := by
    intro v1 v2 q1 q2 h
    obtain ⟨ij, hij, hlt⟩ := orS_sound hA hL h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hij
    simp only [clauseOK, Bool.or_eq_true, Nat.blt_eq]
    rcases hij with rfl | rfl | rfl | rfl <;> simp only at hlt <;> simp [hlt]
  rw [Bool.and_eq_true]
  exact ⟨clause _ _ _ _ (mem _ (by simp)), clause _ _ _ _ (mem _ (by simp))⟩

private theorem full_bit_all (E1 E2 : List (List (Fin p × Fin p))) (M : List (Fin p))
    (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    (h : (gramS A E1 E2 M).testBit (lehmerAux L) = true) : gramBad E1 E2 L M = true := by
  change Nat.testBit (_ &&& _) _ = true at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  unfold gramBad
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  constructor
  · cases hc : E1.any (evPos M) with
    | true => exact Or.inl rfl
    | false =>
      have h1 := h.1
      rw [hc, Bool.cond_false] at h1
      exact Or.inr (posS_sound hA hL h1)
  · cases hc : E1.any (evNeg M) with
    | true => exact Or.inl rfl
    | false =>
      have h2 := h.2
      rw [hc, Bool.cond_false] at h2
      exact Or.inr (negS_sound hA hL h2)

private theorem eq_of_adj (hL : L.Perm (List.finRange p)) {M : List (Fin p)}
    (hM : M.Perm (List.finRange p)) (h : ∀ ij ∈ M.zip M.tail, rk L ij.1 < rk L ij.2) : L = M := by
  have hc : M.IsChain fun a b => rk L a < rk L b := by
    clear hM
    induction M with
    | nil => exact .nil
    | cons a M ih =>
      cases M with
      | nil => exact .singleton _
      | cons b M =>
        refine .cons_cons (h (a, b) (by simp)) (ih fun ij hij => h ij ?_)
        simp only [List.tail_cons] at hij ⊢
        exact List.mem_cons_of_mem _ hij
  have : Trans (fun a b : Fin p => rk L a < rk L b) (fun a b => rk L a < rk L b)
      (fun a b => rk L a < rk L b) := ⟨fun h1 h2 => Nat.lt_trans h1 h2⟩
  have hp : M.Pairwise fun a b => rk L a < rk L b := hc.pairwise
  have hnd : L.Nodup := hL.nodup_iff.mpr (List.nodup_finRange p)
  have hq : L.Pairwise fun a b => rk L a < rk L b := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    unfold rk
    rw [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj]
    exact hij
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (Nat.lt_asymm h2)) hq hp
    (hL.trans hM.symm)

private theorem memB_sound (hA : AtomOK p A) (hL : L.Perm (List.finRange p))
    {B : List (List (Fin p))} (hB : B.all (fun M => M.isPerm (List.finRange p)) = true)
    (h : (memB A B).testBit (lehmerAux L) = true) : B.contains L = true := by
  obtain ⟨a, ha, hb⟩ := (orM_bit _ _).mp h
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ha
  have hMp := List.isPerm_iff.mp (List.all_eq_true.mp hB M hM)
  rw [eq_of_adj hL hMp (andS_sound hA hL hb)]
  exact List.contains_iff_mem.mpr hM

/-! ### Checks over all orders -/

theorem rims_of_sets {m : ℕ} (hA : AtomOK p A) (deps : List (Fin p → SignType))
    (E : List (List (Fin p × Fin p))) (R : List (Rim m p)) (rMs : List ℕ)
    (h : ((List.finRange R.length).all fun i =>
      subM (rMs.getD i.val 0) (Nat.lor (exclS A [] deps E) (rimS A R[i]))) = true) :
    (List.finRange p).permutations'.all (fun L =>
      (List.finRange R.length).all (fun i =>
        !Nat.testBit (rMs.getD i.val 0) (SVC.lehmerAux L) ||
          (exclOK [] deps E L || SVC.rimOK (R[i]) L))) = true := by
  refine List.all_eq_true.mpr fun L hL => List.all_eq_true.mpr fun i hi => ?_
  have hp := List.mem_permutations'.mp hL
  cases hb : Nat.testBit (rMs.getD i.val 0) (SVC.lehmerAux L) with
  | false => rfl
  | true =>
    have := subM_bit (List.all_eq_true.mp h i hi) hb
    change Nat.testBit (_ ||| _) _ = true at this
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    rw [Bool.not_true, Bool.false_or, Bool.or_eq_true]
    exact this.imp (exclS_sound hA hp) (rimS_sound hA hp)

theorem gram_of_sets (hA : AtomOK p A) (deps : List (Fin p → SignType))
    (E1 E2 : List (List (Fin p × Fin p))) (B2 : List (List (Fin p))) (m2 : ℕ)
    (h : subM m2 (Nat.lor (exclS A [] deps E1) (andM p (B2.map (gramS A E1 E2)))) = true) :
    (List.finRange p).permutations'.all (fun L =>
      !Nat.testBit m2 (SVC.lehmerAux L) ||
        (exclOK [] deps E1 L || B2.all (gramBad E1 E2 L))) = true := by
  refine List.all_eq_true.mpr fun L hL => ?_
  have hp := List.mem_permutations'.mp hL
  cases hb : Nat.testBit m2 (SVC.lehmerAux L) with
  | false => rfl
  | true =>
    have := subM_bit h hb
    change Nat.testBit (_ ||| _) _ = true at this
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    rw [Bool.not_true, Bool.false_or, Bool.or_eq_true]
    refine this.imp (exclS_sound hA hp) fun h' => List.all_eq_true.mpr fun M hM => ?_
    exact full_bit_all E1 E2 M hA hp (andM_bit _ _ h' _ (List.mem_map.mpr ⟨M, hM, rfl⟩))

theorem contains_of_sets (hA : AtomOK p A) (deps : List (Fin p → SignType))
    (E : List (List (Fin p × Fin p))) (B2 : List (List (Fin p))) (m2 : ℕ)
    (hB : B2.all (fun M => M.isPerm (List.finRange p)) = true)
    (h : subM m2 (Nat.lor (exclS A [] deps E) (memB A B2)) = true) :
    (List.finRange p).permutations'.all (fun L =>
      !Nat.testBit m2 (SVC.lehmerAux L) || (exclOK [] deps E L || B2.contains L)) = true := by
  refine List.all_eq_true.mpr fun L hL => ?_
  have hp := List.mem_permutations'.mp hL
  cases hb : Nat.testBit m2 (SVC.lehmerAux L) with
  | false => rfl
  | true =>
    have := subM_bit h hb
    change Nat.testBit (_ ||| _) _ = true at this
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    rw [Bool.not_true, Bool.false_or, Bool.or_eq_true]
    exact this.imp (exclS_sound hA hp) (memB_sound hA hp hB)

end Sets


/-! ### Checks over weak orders -/

section Weak

variable {m n p : ℕ} {A : Fin p → Fin p → ℕ}

/-- The mask `q` of a weak order is excluded, or passes one rim, or lies in `X`. -/
def closedS (ex : ℕ) (rims : List ℕ) (X q : ℕ) : Bool :=
  subM q ex || rims.any (fun r => subM q (Nat.lor ex r)) || subM q (Nat.lor ex X)

private theorem orderBit {W : List (List (Fin p))} {q : ℕ}
    (hg : GoodOrd W (List.finRange p) 1 q) : ∀ L ∈ linExts W,
      L.Perm (List.finRange p) ∧ q.testBit (lehmerAux L) = true := fun L hL =>
  ⟨(hg L hL).1, by simpa using (hg L hL).2 0 (by simp)⟩

theorem closed_of_sets (hA : AtomOK p A) (T : List (Fin p × Fin p))
    (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (E : List (List (Fin p × Fin p))) (R : List (Rim m p)) (X : ℕ) (Q : List (Fin p) → Bool)
    (hX : ∀ L : List (Fin p), L.Perm (List.finRange p) → X.testBit (lehmerAux L) = true →
      Q L = true)
    (h : allWOM T p (List.finRange p) 1 (fun _ q =>
      closedS (exclS A forced deps E) (R.map (rimS A)) X q) = true) :
    (weakOrders p T).all (fun W =>
      rimClosedW R (exclOK forced deps E) (linExts W) ||
        (linExts W).all fun L => exclOK forced deps E L || Q L) = true := by
  rw [weakOrders, allWeakOrdersF_eq]
  refine wom_sound T p _ _ _ _ (List.nodup_finRange p) (by rw [List.length_finRange])
    (fun W q hg hc => ?_) h
  have hb := orderBit hg
  have two : ∀ S : ℕ, subM q (Nat.lor (exclS A forced deps E) S) = true →
      ∀ L ∈ linExts W, exclOK forced deps E L = true ∨
        (L.Perm (List.finRange p) ∧ S.testBit (lehmerAux L) = true) := by
    intro S hS L hL
    obtain ⟨hp, hq⟩ := hb L hL
    have := subM_bit hS hq
    change Nat.testBit (_ ||| _) _ = true at this
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    exact this.imp (exclS_sound hA hp) fun h => ⟨hp, h⟩
  unfold closedS at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true] at hc
  rw [Bool.or_eq_true]
  rcases hc with (hc | ⟨r, hr, hc⟩) | hc
  · left
    unfold rimClosedW
    rw [Bool.or_eq_true]
    refine Or.inl (List.all_eq_true.mpr fun L hL => ?_)
    obtain ⟨hp, hq⟩ := hb L hL
    exact exclS_sound hA hp (subM_bit hc hq)
  · left
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
    unfold rimClosedW
    rw [Bool.or_eq_true, List.any_eq_true]
    refine Or.inr ⟨ρ, hρ, List.all_eq_true.mpr fun L hL => ?_⟩
    rw [Bool.or_eq_true]
    exact (two _ hc L hL).imp id fun h => rimS_sound hA h.1 h.2
  · right
    refine List.all_eq_true.mpr fun L hL => ?_
    rw [Bool.or_eq_true]
    exact (two _ hc L hL).imp id fun h => hX L h.1 h.2

theorem check2W_of_sets (hA : AtomOK p A) (S : Fin m → Finset (Fin n)) (P : Fin p → Fin n)
    (sw : Fin m → SignType) (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (E : List (List (Fin p × Fin p))) (R : List (Rim m p)) (T : List (Fin p × Fin p))
    (B2 : List (List (Fin p))) (hval : R.all (rimValid S P sw) = true)
    (hB : B2.all (fun M => M.isPerm (List.finRange p)) = true)
    (h : allWOM T p (List.finRange p) 1 (fun _ q =>
      closedS (exclS A forced deps E) (R.map (rimS A)) (memB A B2) q) = true) :
    check2W S P sw forced deps E R T B2 = true := by
  unfold check2W
  rw [Bool.and_eq_true]
  exact ⟨hval, closed_of_sets hA T forced deps E R _ (fun L => B2.contains L)
    (fun L hL h => memB_sound hA hL hB h) h⟩

theorem check1W_of_sets (hA : AtomOK p A) (S : Fin m → Finset (Fin n)) (P : Fin p → Fin n)
    (sw : Fin m → SignType) (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (E1 E2 : List (List (Fin p × Fin p))) (R : List (Rim m p)) (T : List (Fin p × Fin p))
    (B2 : List (List (Fin p))) (hval : R.all (rimValid S P sw) = true)
    (h : allWOM T p (List.finRange p) 1 (fun _ q =>
      closedS (exclS A forced deps E1) (R.map (rimS A)) (andM p (B2.map (gramS A E1 E2))) q)
        = true) :
    check1W S P sw forced deps E1 E2 R T B2 = true := by
  unfold check1W
  rw [Bool.and_eq_true]
  refine ⟨hval, closed_of_sets hA T forced deps E1 R _ (fun L => B2.all (gramBad E1 E2 L))
    (fun L hL h => List.all_eq_true.mpr fun M hM => ?_) h⟩
  exact full_bit_all E1 E2 M hA hL (andM_bit _ _ h _ (List.mem_map.mpr ⟨M, hM, rfl⟩))

/-! `SVC.checkW`, whose masks are built by a fold over all orders -/

private theorem aux_of_all (T : List (Fin p × Fin p)) (f : List (List (Fin p)) → Bool)
    (fuel : ℕ) : ∀ (rem : List (Fin p)) (acc : List (List (Fin p))),
    (weakOrdersAux T fuel rem).all (fun W => f (acc.reverse ++ W)) = true →
      allWeakOrdersAux T f fuel rem acc = true := by
  induction fuel with
  | zero => intro rem acc h; simpa [weakOrdersAux, allWeakOrdersAux] using h
  | succ fuel ih =>
    intro rem acc h
    simp only [weakOrdersAux, allWeakOrdersAux] at h ⊢
    split_ifs at h ⊢ with he
    · simpa using h
    · refine List.all_eq_true.mpr fun B hB => ih _ _ (List.all_eq_true.mpr fun W hW => ?_)
      have := List.all_eq_true.mp h (B :: W)
        (List.mem_flatMap.mpr ⟨B, hB, List.mem_map.mpr ⟨W, hW, rfl⟩⟩)
      simpa using this

private theorem lor_bit_mono {a b k : ℕ} (h : a.testBit k = true) :
    (a ||| b).testBit k = true := by
  rw [Nat.testBit_or, h, Bool.true_or]

private theorem built (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (R : List (Rim m p)) (l : List (List (Fin p))) : ∀ (ex₀ : ℕ) (r₀ : List ℕ),
    r₀.length = R.length →
    let res := l.foldl (fun (exM, rMs) L' =>
      let idx := lehmerAux L'
      let bit := 1 <<< idx
      if exclOK_svc forced deps L' then (exM ||| bit, rMs)
      else
        let rMs' := List.zipWith (fun ρ msk => if rimOK ρ L' then msk ||| bit else msk) R rMs
        (exM, rMs')) (ex₀, r₀)
    res.2.length = R.length ∧
      (∀ k, ex₀.testBit k = true → res.1.testBit k = true) ∧
      (∀ i k, (r₀.getD i 0).testBit k = true → (res.2.getD i 0).testBit k = true) ∧
      (∀ L ∈ l, exclOK_svc forced deps L = true → res.1.testBit (lehmerAux L) = true) ∧
      (∀ L ∈ l, ∀ i (hi : i < R.length), rimOK (R[i]) L = true →
        res.1.testBit (lehmerAux L) = true ∨ (res.2.getD i 0).testBit (lehmerAux L) = true) := by
  have self : ∀ a k : ℕ, (a ||| (1 <<< k)).testBit k = true := by
    intro a k
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.or_true]
  induction l with
  | nil => exact fun ex₀ r₀ h => ⟨h, fun _ h => h, fun _ _ h => h, by simp, by simp⟩
  | cons L' ls ih =>
    intro ex₀ r₀ hr₀
    simp only [List.foldl_cons]
    by_cases he : exclOK_svc forced deps L' = true
    · simp only [he, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (ex₀ ||| (1 <<< lehmerAux L')) r₀ hr₀
      refine ⟨h1, fun k hk => h2 k (lor_bit_mono hk), h3, fun L hL hx => ?_, fun L hL i hi hx => ?_⟩
      · rcases List.mem_cons.mp hL with rfl | hL
        · exact h2 _ (self _ _)
        · exact h4 L hL hx
      · rcases List.mem_cons.mp hL with rfl | hL
        · exact Or.inl (h2 _ (self _ _))
        · exact h5 L hL i hi hx
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hlen : (List.zipWith (fun ρ msk => if rimOK ρ L' then msk ||| (1 <<< lehmerAux L')
          else msk) R r₀).length = R.length := by simp [hr₀]
      have get : ∀ i, i < R.length → (List.zipWith (fun ρ msk => if rimOK ρ L' then
          msk ||| (1 <<< lehmerAux L') else msk) R r₀).getD i 0 =
          if h : i < R.length then (if rimOK (R[i]) L' then r₀.getD i 0 ||| (1 <<< lehmerAux L')
            else r₀.getD i 0) else 0 := by
        intro i hi
        have hi0 : i < r₀.length := hr₀ ▸ hi
        rw [dite_eq_left hi]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0]
        rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih ex₀ _ hlen
      have keep : ∀ i k, (r₀.getD i 0).testBit k = true →
          ((List.zipWith (fun ρ msk => if rimOK ρ L' then msk ||| (1 <<< lehmerAux L')
            else msk) R r₀).getD i 0).testBit k = true := by
        intro i k hk
        by_cases hi : i < R.length
        · rw [get i hi, dite_eq_left hi]
          split_ifs
          · exact lor_bit_mono hk
          · exact hk
        · have : r₀.getD i 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, hr₀, not_lt.mp hi]
          rw [this] at hk
          simp at hk
      refine ⟨h1, h2, fun i k hk => h3 i k (keep i k hk), fun L hL hx => ?_,
        fun L hL i hi hx => ?_⟩
      · rcases List.mem_cons.mp hL with rfl | hL
        · exact absurd hx he
        · exact h4 L hL hx
      · rcases List.mem_cons.mp hL with rfl | hL
        · refine Or.inr (h3 i _ ?_)
          rw [get i hi, dite_eq_left hi, ite_eq_left hx]
          exact self _ _
        · exact h5 L hL i hi hx

private theorem fold_bit (l : List (List (Fin p))) (k : ℕ) : ∀ acc : ℕ,
    (l.foldl (fun acc L => acc ||| (1 <<< lehmerAux L)) acc).testBit k = true →
      acc.testBit k = true ∨ ∃ L ∈ l, lehmerAux L = k := by
  induction l with
  | nil => exact fun acc h => Or.inl h
  | cons a l ih =>
    intro acc h
    rcases ih _ h with h | ⟨L, hL, e⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      exact h.imp id fun e => ⟨a, by simp, e⟩
    · exact Or.inr ⟨L, List.mem_cons_of_mem _ hL, e⟩

theorem checkW_of_sets (hA : AtomOK p A) (S : Fin m → Finset (Fin n)) (P : Fin p → Fin n)
    (sw : Fin m → SignType) (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (R : List (Rim m p)) (T : List (Fin p × Fin p)) (hval : R.all (rimValid S P sw) = true)
    (hbij : checkBijection p = true)
    (h : allWOM T p (List.finRange p) 1 (fun _ q =>
      closedS (exclS A forced deps []) (R.map (rimS A)) 0 q) = true) :
    checkW S P sw forced deps R T = true := by
  unfold checkW
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hval, hbij⟩, ?_⟩
  obtain ⟨h1, -, -, h4, h5⟩ := built forced deps R (List.finRange p).permutations' 0
    (R.map fun _ => 0) (by simp)
  change (buildMasks forced deps R).2.length = R.length at h1
  change ∀ L ∈ (List.finRange p).permutations', exclOK_svc forced deps L = true →
    (buildMasks forced deps R).1.testBit (lehmerAux L) = true at h4
  change ∀ L ∈ (List.finRange p).permutations', ∀ i (hi : i < R.length), rimOK (R[i]) L = true →
    (buildMasks forced deps R).1.testBit (lehmerAux L) = true ∨
      ((buildMasks forced deps R).2.getD i 0).testBit (lehmerAux L) = true at h5
  dsimp only
  unfold checkW_aux
  generalize buildMasks forced deps R = pM at h1 h4 h5 ⊢
  refine aux_of_all T _ p _ [] ?_
  rw [allWeakOrdersF_eq]
  refine wom_sound T p _ _ _ _ (List.nodup_finRange p) (by rw [List.length_finRange])
    (fun W q hg hc => ?_) h
  have hb := orderBit hg
  have exc : ∀ L : List (Fin p), exclOK forced deps [] L = true →
      exclOK_svc forced deps L = true := by
    intro L h
    simpa [exclOK, exclOK_svc] using h
  have key : ∀ X : ℕ, (∀ L ∈ linExts W, X.testBit (lehmerAux L) = true) →
      let w := (linExts W).foldl (fun acc L => acc ||| (1 <<< lehmerAux L)) 0
      ((w &&& X) == w) = true := by
    intro X hX w
    rw [beq_iff_eq]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and]
    cases hk : w.testBit k with
    | false => rfl
    | true =>
      rcases fold_bit _ _ _ hk with h0 | ⟨L, hL, rfl⟩
      · simp at h0
      · rw [hX L hL]; rfl
  simp only [List.reverse_nil, List.nil_append, Bool.or_eq_true, List.any_eq_true]
  unfold closedS at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true] at hc
  have first : subM q (exclS A forced deps []) = true → ∀ L ∈ linExts W,
      pM.1.testBit (lehmerAux L) = true := by
    intro hc L hL
    obtain ⟨hp, hq⟩ := hb L hL
    exact h4 L (List.mem_permutations'.mpr hp) (exc L (exclS_sound hA hp (subM_bit hc hq)))
  rcases hc with (hc | ⟨r, hr, hc⟩) | hc
  · exact Or.inl (key _ (first hc))
  · right
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    have hi' : i < pM.2.length := h1 ▸ hi
    refine ⟨pM.2[i], List.getElem_mem hi', key _ fun L hL => ?_⟩
    obtain ⟨hp, hq⟩ := hb L hL
    have hm := List.mem_permutations'.mpr hp
    have := subM_bit hc hq
    change Nat.testBit (_ ||| _) _ = true at this
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases this with h | h
    · exact Or.inl (h4 L hm (exc L (exclS_sound hA hp h)))
    · have hg : pM.2.getD i 0 = pM.2[i] := by simp [List.getD_eq_getElem?_getD, hi']
      exact hg ▸ h5 L hm i hi (rimS_sound hA hp h)
  · have : subM q (exclS A forced deps []) = true := by
      have e : ∀ x : ℕ, Nat.lor x 0 = x := fun x => Nat.or_zero x
      rwa [e] at hc
    exact Or.inl (key _ (first this))

end Weak

theorem checkBij5 : checkBijection 5 = true := by decide +kernel
theorem checkBij6 : checkBijection 6 = true := by decide +kernel

end Minimality.PL29
