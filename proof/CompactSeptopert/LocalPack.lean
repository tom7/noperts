module

public import CompactSeptopert.LocalCheck

@[expose] public section

/-!
# The trees of the local charts, packed into a number

`Ok` asks for some tree that passes the test, so nothing has to be proved about the meaning of the digits: the test vouches for the tree that comes out. The lowest
digits are first. The contacts for each power of `s` have the sum 0, so the last one isn't stored.
-/

namespace CompactSeptopert.Local

variable {α : Type}

/-- `w` binary digits, for a number with sign. -/
def num (w D : Nat) : Int := Int.sub (Int.ofNat (Nat.mod D (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 (Nat.sub w 1)))

/-- `n` contacts with numbers of `w` digits; `s0`, `s1`, `s2` is the sum of those before. -/
def rdContacts (w : Nat) : Nat → Nat → Int → Int → Int → (List Contact → Nat → α) → α
  | 0, D, _, _, _, k => k [] D
  | 1, D, s0, s1, s2, k => k [⟨Nat.mod D 8, Nat.mod (Nat.div D 8) 8, Int.neg s0, Int.neg s1, Int.neg s2⟩] (Nat.div D 64)
  | .succ (.succ n), D, s0, s1, s2, k =>
    let c0 := num w (Nat.div D 64)
    let c1 := num w (Nat.div D (Nat.pow 2 (Nat.add 6 w)))
    let c2 := num w (Nat.div D (Nat.pow 2 (Nat.add 6 (Nat.mul 2 w))))
    rdContacts w (.succ n) (Nat.div D (Nat.pow 2 (Nat.add 6 (Nat.mul 3 w)))) (Int.add s0 c0) (Int.add s1 c1) (Int.add s2 c2) fun l D' =>
      k (⟨Nat.mod D 8, Nat.mod (Nat.div D 8) 8, c0, c1, c2⟩ :: l) D'

/-- The contacts for `n` powers of `s`. -/
def rdLists (w : Nat) : Nat → Nat → (List (List Contact) → Nat → α) → α
  | 0, D, k => k [] D
  | .succ n, D, k => rdContacts w (Nat.mod D 16) (Nat.div D 16) 0 0 0 fun l D => rdLists w n D fun L D => k (l :: L) D

/-- A leaf: the size of its numbers, the multipliers if there are any, the contacts. -/
def rdLeaf (n D : Nat) (k : Tree → Nat → α) : α :=
  let cb := Nat.mod D 32
  match Nat.mod (Nat.div D 32) 2 with
  | 0 => rdLists (Nat.add cb 1) n (Nat.div D 64) fun L D => k (.leaf cb 0 0 L) D
  | _ =>
    let m := Nat.pow 2 (Nat.mod (Nat.div D 64) 32)
    rdLists (Nat.add cb 1) n (Nat.div D (Nat.mul 2048 (Nat.mul m m))) fun L D' =>
      k (.leaf cb (Nat.mod (Nat.div D 2048) m) (Nat.mod (Nat.div D (Nat.mul 2048 m)) m) L) D'

/-- A tree of depth less than `f`. -/
def rdTree (n : Nat) : Nat → Nat → (Tree → Nat → α) → α
  | 0, D, k => k (.out 0 0) D
  | .succ f, D, k =>
    match Nat.mod D 2 with
    | 0 =>
      match Nat.mod (Nat.div D 2) 8 with
      | 5 => k (.out (Nat.mod (Nat.div D 16) 4) (Nat.mod (Nat.div D 64) 8)) (Nat.div D 512)
      | i => rdTree n f (Nat.div D 16) fun l D => rdTree n f D fun r D => k (.split i l r) D
    | _ => rdLeaf n (Nat.div D 2) k

theorem rdContacts_true {w : Nat} : ∀ {n D : Nat} {s0 s1 s2 : Int} {k : List Contact → Nat → Bool}, rdContacts w n D s0 s1 s2 k = true → ∃ l D', k l D' = true
  | 0, _, _, _, _, _, h => ⟨_, _, h⟩
  | 1, _, _, _, _, _, h => ⟨_, _, h⟩
  | .succ (.succ n), _, _, _, _, _, h => let ⟨_, _, h⟩ := rdContacts_true (n := .succ n) h; ⟨_, _, h⟩

theorem rdLists_true {w : Nat} : ∀ {n D : Nat} {k : List (List Contact) → Nat → Bool}, rdLists w n D k = true → ∃ L D', k L D' = true
  | 0, _, _, h => ⟨_, _, h⟩
  | .succ _, _, _, h => let ⟨_, _, h⟩ := rdContacts_true h; let ⟨_, _, h⟩ := rdLists_true h; ⟨_, _, h⟩

theorem rdLeaf_true {n D : Nat} {k : Tree → Nat → Bool} (h : rdLeaf n D k = true) : ∃ T D', k T D' = true := by
  unfold rdLeaf at h
  dsimp only at h
  split at h <;> exact let ⟨_, _, h⟩ := rdLists_true h; ⟨_, _, h⟩

theorem rdTree_true {n : Nat} : ∀ {f D : Nat} {k : Tree → Nat → Bool}, rdTree n f D k = true → ∃ T D', k T D' = true
  | 0, _, _, h => ⟨_, _, h⟩
  | .succ _, _, _, h => by
    unfold rdTree at h
    split at h
    · split at h
      · exact ⟨_, _, h⟩
      · exact let ⟨_, _, h⟩ := rdTree_true h; let ⟨_, _, h⟩ := rdTree_true h; ⟨_, _, h⟩
    · exact rdLeaf_true h

variable [Solid]

/-- The test for the charts `C k`, for all `k` in a list. -/
def tests (C : Nat → Chart) (lo hi : V5 Int) : List Nat → Nat → Bool
  | [], _ => true
  | k :: l, D => rdTree (Nat.succ (C k).E) 32 D fun T D => test (C k) lo hi T && tests C lo hi l D

/-- The charts `C k` for the `k` in a list are correct. -/
def Oks (C : Nat → Chart) (lo hi : V5 Int) (l : List Nat) : Prop := ∀ k ∈ l, Ok (C k) lo hi

theorem oks_of_tests {C : Nat → Chart} {lo hi : V5 Int} : ∀ {l : List Nat} (D : Nat), tests C lo hi l D = true → Oks C lo hi l
  | [], _, _ => fun _ h => nomatch h
  | k :: l, D, h => by
    obtain ⟨T, D', h⟩ := rdTree_true h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨T, h.1⟩
    · exact oks_of_tests D' h.2 j hj

/-- All six faces of the cube of rotations. -/
def faces : List Nat := [0, 1, 2, 3, 4, 5]

theorem Oks.all {C : Nat → Chart} {lo hi : V5 Int} (h : Oks C lo hi faces) (i : Fin 3) (e : Fin 2) : Ok (C (2 * i + e)) lo hi := h _ (by revert i e; decide)

end CompactSeptopert.Local

end
