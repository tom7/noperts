module

public import Minimality.SilS0XA

/-!
# One more corner of an outline

If the heights along the outline of a view have one peak, there is an inward motion, so the solid is Rupert. Here `Minimality.H21.RobUni z` says
that the heights `z` around a cycle have one peak, also after small changes of the heights. What happens to this if the outline gets one
more corner? This is a question about lists of numbers:

* `robUni_iff`: The condition for a list `z 0, …, z k` instead of a cycle.
* `robUni_addCorner_iff`: When there is still one peak after we put a corner with the height `p` between the last and the first corner.
* `robUni_addCorner_or_iff`: The new corner is one of two, with the height `p` or `q`, and we can choose. The segment between its two neighbors
  crosses the segment between the two candidates. This happens at a quadrilateral face that is seen as a segment, see `TwoOutlines.lean`.

When to use this: if a small tilt of the view brings a hidden vertex to the outline, and you want to know which tilt is good. All three
theorems are equivalences, so they also say when a view of this kind can't help.
-/

@[expose] public section

open Finset Minimality.H21

namespace MinimalityLibrary

namespace OneMoreCorner

variable {k : ℕ}

/-- The step from `i` to `j` around the cycle, if `i` is not after `j` in the list. -/
theorem add_step {i j : ZMod (k + 1)} (h : i.val ≤ j.val) : i + ((j.val - i.val : ℕ) : ZMod (k + 1)) = j := by
  rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]

/-- The step from `i` to `j` around the cycle, if `j` is not after `i` in the list. -/
theorem add_step_back {i j : ZMod (k + 1)} (h : j.val ≤ i.val) : i + ((k + 1 - (i.val - j.val) : ℕ) : ZMod (k + 1)) = j := by
  have hi := ZMod.val_lt i
  rw [Nat.cast_sub (by omega), Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
  ring

/-- The place that is `j` steps after `i`: The end of the list is between them, or it isn't. -/
theorem val_add_step (i : ZMod (k + 1)) {j : ℕ} (hj : j < k + 1) :
    i.val + j < k + 1 ∧ (i + (j : ZMod (k + 1))).val = i.val + j ∨ k + 1 ≤ i.val + j ∧ (i + (j : ZMod (k + 1))).val + (k + 1) = i.val + j := by
  have hi := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  rcases lt_or_ge (i.val + j) (k + 1) with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    exact Or.inr ⟨h, by omega⟩

/-- **One peak, for a list instead of a cycle.** `RobUni z` says that the cycle has one peak, also after small changes of the heights. This is
true if and only if for no four places `a < b < c < d` one of the pairs `a`, `c` and `b`, `d` is nowhere below the other pair. -/
theorem robUni_iff {z : ZMod (k + 1) → ℝ} : RobUni z ↔ ∀ a b c d : ZMod (k + 1), a.val < b.val → b.val < c.val → c.val < d.val →
    ¬ max (z b) (z d) ≤ min (z a) (z c) ∧ ¬ max (z a) (z c) ≤ min (z b) (z d) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · intro h a b c d hab hbc hcd
    have hd := ZMod.val_lt d
    have h1 := h a (b.val - a.val) (c.val - a.val) (d.val - a.val) (by omega) (by omega) (by omega) (by omega)
    have h2 := h b (c.val - b.val) (d.val - b.val) (k + 1 - (b.val - a.val)) (by omega) (by omega) (by omega) (by omega)
    rw [add_step (by omega), add_step (by omega), add_step (by omega)] at h1
    rw [add_step (by omega), add_step (by omega), add_step_back (by omega)] at h2
    exact ⟨fun ⟨⟨ba, da⟩, bc, dc⟩ => h1 ⟨ba, bc, da, dc⟩, fun ⟨⟨ab, cb⟩, ad, cd⟩ => h2 ⟨cb, cd, ab, ad⟩⟩
  · intro h i b c d hb hbc hcd hd ⟨bi, bc, di, dc⟩
    have hi := ZMod.val_lt i
    have eb := val_add_step i (by omega : b < k + 1)
    have ec := val_add_step i (by omega : c < k + 1)
    -- the end of the list is after `d`, between `c` and `d`, between `b` and `c`, or before `b`
    rcases val_add_step i hd with ed | ed
    · exact (h i (i + b) (i + c) (i + d) (by omega) (by omega) (by omega)).1 ⟨⟨bi, di⟩, bc, dc⟩
    rcases ec with ec | ec
    · exact (h (i + d) i (i + b) (i + c) (by omega) (by omega) (by omega)).2 ⟨⟨di, bi⟩, dc, bc⟩
    rcases eb with eb | eb
    · exact (h (i + c) (i + d) i (i + b) (by omega) (by omega) (by omega)).1 ⟨⟨dc, bc⟩, di, bi⟩
    · exact (h (i + b) (i + c) (i + d) i (by omega) (by omega) (by omega)).2 ⟨⟨bc, dc⟩, bi, di⟩

/-- The cycle `r 0, …, r k, p`: one more corner `p` between the last corner of `r` and the first one. -/
def addCorner {α : Type*} (r : ZMod (k + 1) → α) (p : α) : ZMod (k + 2) → α := Fin.snoc (α := fun _ => α) (n := k + 1) r p

theorem addCorner_castSucc {α : Type*} (r : ZMod (k + 1) → α) (p : α) (i : Fin (k + 1)) : addCorner r p i.castSucc = r i :=
  Fin.snoc_castSucc (α := fun _ => α) p r i

theorem addCorner_last {α : Type*} (r : ZMod (k + 1) → α) (p : α) : addCorner r p (Fin.last (k + 1)) = p :=
  Fin.snoc_last (α := fun _ => α) p r

theorem comp_addCorner {α β : Type*} (f : α → β) (r : ZMod (k + 1) → α) (p : α) :
    (fun i => f (addCorner r p i)) = addCorner (fun i => f (r i)) (f p) :=
  funext fun i => Fin.lastCases (motive := fun i => f (addCorner r p i) = addCorner (fun i => f (r i)) (f p) i)
    (by rw [addCorner_last, addCorner_last]) (fun i => by rw [addCorner_castSucc, addCorner_castSucc]) i

variable {z : ZMod (k + 1) → ℝ} {p q : ℝ}

/-- **One more corner.** Put a corner with the height `p` between the last corner of an outline, `-1`, and the first one, `0`. The new outline has one
peak if and only if the old one has, and the new corner is not a second valley or a second peak: There is no other corner `i` such that `p` and
`z i` are both at most as high as the two neighbors of the new corner, or both at least as high. -/
theorem robUni_addCorner_iff : RobUni (addCorner z p) ↔ RobUni z ∧ ∀ i, i ≠ 0 → i ≠ -1 →
    ¬ max (z i) p ≤ min (z 0) (z (-1)) ∧ ¬ max (z 0) (z (-1)) ≤ min (z i) p := by
  have e1 : RobUni z ↔ ∀ a b c d : Fin (k + 1), a < b → b < c → c < d →
    ¬ max (z b) (z d) ≤ min (z a) (z c) ∧ ¬ max (z a) (z c) ≤ min (z b) (z d) := robUni_iff
  have e2 : RobUni (addCorner z p) ↔ ∀ a b c d : Fin (k + 2), a < b → b < c → c < d →
    ¬ max (addCorner z p b) (addCorner z p d) ≤ min (addCorner z p a) (addCorner z p c) ∧
      ¬ max (addCorner z p a) (addCorner z p c) ≤ min (addCorner z p b) (addCorner z p d) := robUni_iff
  have el : (-1 : ZMod (k + 1)) = Fin.last k := Fin.ext (ZMod.val_neg_one k)
  have old := addCorner_castSucc z p
  have new := addCorner_last z p
  rw [e1, e2, el]
  constructor
  · intro h
    refine ⟨fun a b c d hab hbc hcd => ?_, fun (i : Fin (k + 1)) h0 hl => ?_⟩
    · have := h a.castSucc b.castSucc c.castSucc d.castSucc hab hbc hcd
      rwa [old, old, old, old] at this
    · have := h (Fin.castSucc 0) i.castSucc (Fin.last k).castSucc (Fin.last (k + 1)) (Fin.pos_of_ne_zero h0) (Fin.lt_last_iff_ne_last.2 hl)
        (Fin.castSucc_lt_last _)
      rwa [old, old, old, new] at this
  · rintro ⟨h, hp⟩ a b c d hab hbc hcd
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 (hcd.trans_le (Fin.le_last d)).ne
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (hbc.trans (Fin.castSucc_lt_last c)).ne
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans (Fin.castSucc_lt_last b)).ne
    rw [Fin.castSucc_lt_castSucc_iff] at hab hbc
    rw [old, old, old]
    rcases Fin.eq_castSucc_or_eq_last d with ⟨d, rfl⟩ | rfl
    · rw [old]
      exact h a b c d hab hbc (Fin.castSucc_lt_castSucc_iff.1 hcd)
    rw [new]
    -- The new corner and `b` are one pair. For the other pair, the two neighbors of the new corner are at least as good as `a` and `c`.
    have hb := hp b ((Fin.zero_le a).trans_lt hab).ne' (hbc.trans_le (Fin.le_last c)).ne
    have first : a = 0 ∨ _ := (eq_or_ne a 0).imp_right fun ha => h 0 a b c (Fin.pos_of_ne_zero ha) hab hbc
    have last : c = Fin.last k ∨ _ := (eq_or_ne c (Fin.last k)).imp_right fun hc => h a b c (Fin.last k) hab hbc (Fin.lt_last_iff_ne_last.2 hc)
    refine ⟨fun H => hb.1 (H.trans (le_min ?_ ?_)), fun H => hb.2 ((max_le ?_ ?_).trans H)⟩
    · rcases first with rfl | hf
      exacts [min_le_left _ _, (lt_of_not_ge fun h0 => hf.2 (max_le h0 ((le_max_left _ _).trans H))).le]
    · rcases last with rfl | hl
      exacts [min_le_right _ _, (lt_of_not_ge fun h0 => hl.1 (max_le ((le_max_left _ _).trans H) h0)).le]
    · rcases first with rfl | hf
      exacts [le_max_left _ _, (lt_of_not_ge fun h0 => hf.1 (le_min h0 (H.trans (min_le_left _ _)))).le]
    · rcases last with rfl | hl
      exacts [le_max_right _ _, (lt_of_not_ge fun h0 => hl.2 (le_min (H.trans (min_le_left _ _)) h0)).le]

/-- **One of two corners.** An outline has the corners `A` (the last one) and `B` (the first one). Between them we put a corner with the height `p` or
one with the height `q`, where the segments `AB` and `pq` cross, so they have a common height. When does one of the two new outlines have one
peak? The old outline has to have one peak. Moreover, `p` or `q` is strictly between the heights of `A` and `B`, or all other corners are higher
than the lower one of `A` and `B`, or all other corners are lower than the higher one. The case that all four heights are equal is excluded. -/
theorem robUni_addCorner_or_iff (hX : ∃ h ∈ openSegment ℝ (z 0) (z (-1)), h ∈ openSegment ℝ p q) (hne : z 0 ≠ z (-1) ∨ p ≠ q) :
    RobUni (addCorner z p) ∨ RobUni (addCorner z q) ↔
      RobUni z ∧ ((∃ y ∈ ({p, q} : Set ℝ), min (z 0) (z (-1)) < y ∧ y < max (z 0) (z (-1))) ∨
        (∀ i, i ≠ 0 → i ≠ -1 → min (z 0) (z (-1)) < z i) ∨ ∀ i, i ≠ 0 → i ≠ -1 → z i < max (z 0) (z (-1))) := by
  have key : (RobUni (addCorner z p) ∨ RobUni (addCorner z q)) ↔ ∃ y ∈ ({p, q} : Set ℝ), RobUni (addCorner z y) := by simp
  rw [key]
  simp only [robUni_addCorner_iff]
  set m := min (z 0) (z (-1))
  set M := max (z 0) (z (-1))
  constructor
  · rintro ⟨y, hy, h, H⟩
    refine ⟨h, ?_⟩
    rcases le_or_gt y m with h1 | h1
    · exact Or.inr (Or.inl fun i h0 hl => lt_of_not_ge fun hi => (H i h0 hl).1 (max_le hi h1))
    rcases le_or_gt M y with h2 | h2
    · exact Or.inr (Or.inr fun i h0 hl => lt_of_not_ge fun hi => (H i h0 hl).2 (le_min hi h2))
    exact Or.inl ⟨y, hy, h1, h2⟩
  · -- the common height of the two segments
    have bounds : ∀ {a b h : ℝ}, h ∈ openSegment ℝ a b → min a b ≤ h ∧ h ≤ max a b ∧ (a ≠ b → min a b < h ∧ h < max a b) := by
      intro a b h hh
      have h1 := segment_eq_uIcc a b ▸ openSegment_subset_segment ℝ a b hh
      exact ⟨h1.1, h1.2, fun hab => (openSegment_eq_Ioo' hab ▸ hh : h ∈ Set.Ioo (min a b) (max a b))⟩
    obtain ⟨h, h1, h2⟩ := hX
    obtain ⟨a1, a2, a3⟩ := bounds h1
    obtain ⟨b1, b2, b3⟩ := bounds h2
    have low : ∃ y ∈ ({p, q} : Set ℝ), y < M := by
      have : min p q < M := hne.elim (fun e => b1.trans_lt (a3 e).2) fun e => (b3 e).1.trans_le a2
      exact (min_lt_iff.1 this).elim (fun h => ⟨p, by simp, h⟩) fun h => ⟨q, by simp, h⟩
    have high : ∃ y ∈ ({p, q} : Set ℝ), m < y := by
      have : m < max p q := hne.elim (fun e => (a3 e).1.trans_le b2) fun e => a1.trans_lt (b3 e).2
      exact (lt_max_iff.1 this).elim (fun h => ⟨p, by simp, h⟩) fun h => ⟨q, by simp, h⟩
    rintro ⟨hz, ⟨y, hy, h1, h2⟩ | H | H⟩
    · exact ⟨y, hy, hz, fun i _ _ => ⟨fun h => h1.not_ge ((le_max_right _ _).trans h), fun h => h2.not_ge (h.trans (min_le_right _ _))⟩⟩
    · obtain ⟨y, hy, h2⟩ := low
      exact ⟨y, hy, hz, fun i h0 hl => ⟨fun h => (H i h0 hl).not_ge ((le_max_left _ _).trans h), fun h => h2.not_ge (h.trans (min_le_right _ _))⟩⟩
    · obtain ⟨y, hy, h1⟩ := high
      exact ⟨y, hy, hz, fun i h0 hl => ⟨fun h => h1.not_ge ((le_max_right _ _).trans h), fun h => (H i h0 hl).not_ge (h.trans (min_le_left _ _))⟩⟩

/-- **Both outlines can have two peaks.** The corners `B`, `D`, `C`, `A` have the heights 2, 4, 0, 1, so this outline has one peak. It goes up from
`C` to `A`, `B` and `D`. A corner with the height 0 between `A` and `B` is a second valley, and one with the height 3 is a second peak. The segment
from 0 to 3 crosses the segment `AB` at the height 3/2. A solid with this view, in the direction of the third axis, has the vertices
`A = (0, 0, 1)`, `B = (1, 0, 2)`, `C = (0, -1, 0)`, `D = (1, -1, 4)`, `p = (1/2, 0, 0)` and `q = (1/2, 0, 3)`. -/
theorem both_have_two_peaks : RobUni (k := 4) ![2, 4, 0, 1] ∧ ¬ RobUni (addCorner (k := 3) ![2, 4, 0, 1] 0) ∧
    ¬ RobUni (addCorner (k := 3) ![2, 4, 0, 1] 3) := by
  refine ⟨robUni_iff.2 fun (a : Fin 4) (b : Fin 4) (c : Fin 4) (d : Fin 4) (hab : a < b) (hbc : b < c) (hcd : c < d) => ?_,
    fun h => (robUni_addCorner_iff.1 h).2 2 (by decide) (by decide) |>.1 ?_, fun h => (robUni_addCorner_iff.1 h).2 1 (by decide) (by decide) |>.2 ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by omega
    norm_num
  all_goals norm_num [Fin.last]

end OneMoreCorner

end MinimalityLibrary
