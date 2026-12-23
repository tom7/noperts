module

public import Minimality.SVCLex

@[expose] public section

/-!
# Fast kernel form of the type-29 weak-order checks

For a weak order `W` the set of Lehmer indices of its linear extensions is built as one `Nat`
bit mask while the weak orders are enumerated (the mask of a tail is shared by all blocks placed
before it, each arrangement of a block being one shift).  "Every extension lies in the mask `M`"
is then one `Nat.land`, instead of a list of permutations and a Lehmer index per extension.
-/

set_option autoImplicit false

namespace Minimality.PL29

open Minimality.SVC

variable {p : ℕ}

/-- Mask of the orders `perm ++ rest`, `perm` an arrangement of the block `B` (of length the
first argument), `rem` the points of `B` and `rest`, `m` the mask of the orders `rest`. -/
def blkM : ℕ → List (Fin p) → List (Fin p) → ℕ → ℕ
  | 0, _, _, m => m
  | k + 1, B, rem, m => B.foldl (fun acc b => Nat.lor acc (Nat.shiftLeft
      (blkM k (B.erase b) (rem.erase b) m)
      (Nat.mul (rem.countP fun y => decide (y < b)) (fact (rem.length - 1))))) 0

/-- Every extension of the weak order with mask `m` lies in one of `rMs`, or all lie in `m2`. -/
def fastOK (rMs : List Nat) (m2 m : Nat) : Bool :=
  rMs.any (fun rM => Nat.beq (Nat.land m rM) m) || Nat.beq (Nat.land m m2) m

/-- `allWeakOrdersF`, handing on as well the mask of the Lehmer offsets of the linear extensions
(`q` is the mask of the offsets of the blocks already placed). -/
def allWOM (T : List (Fin p × Fin p)) :
    ℕ → List (Fin p) → Nat → (List (List (Fin p)) → Nat → Bool) → Bool
  | 0, _, q, f => f [] q
  | fuel + 1, rem, q, f =>
    if rem.isEmpty then f [] q
    else allCliquesF T [] rem fun B =>
      allWOM T fuel (rem.filter fun x => !B.contains x) (blkM B.length B rem q)
        (fun W m => f (B :: W) m)

/-- The check on one weak order, as the case files state it. -/
def okW (rMs : List Nat) (m2 : Nat) (W : List (List (Fin p))) : Bool :=
  let exts := linExts W
  rMs.any (fun rM => exts.all fun L => Nat.testBit rM (lehmerAux L)) ||
    exts.all fun L => Nat.testBit m2 (lehmerAux L)

/-! ### Soundness -/

/-- The orders of `W` are orders of `rem`, and `m` holds `q` shifted by their indices. -/
def GoodOrd (W : List (List (Fin p))) (rem : List (Fin p)) (q m : Nat) : Prop :=
  ∀ L ∈ linExts W, L.Perm rem ∧ ∀ a, q.testBit a = true → m.testBit (a + lehmerAux L) = true

private theorem foldl_lor_bit {α : Type*} (g : α → Nat) (k : Nat) (l : List α) (acc : Nat) :
    (l.foldl (fun acc b => Nat.lor acc (g b)) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ b ∈ l, (g b).testBit k = true := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    change (acc ||| g a).testBit k = true ∨ _ ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true]
    simp [or_assoc]

private theorem lehmer_cnt (b : Fin p) (xs : List (Fin p)) :
    xs.foldl (fun acc y => if y < b then acc + 1 else acc) 0 =
      xs.countP fun y => decide (y < b) := by
  have : ∀ acc, xs.foldl (fun acc y => if y < b then acc + 1 else acc) acc =
      acc + xs.countP fun y => decide (y < b) := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.countP_cons]
      by_cases h : a < b <;> simp [h]; omega
  simpa using this 0

private theorem filter_erase (rem B : List (Fin p)) (b : Fin p) (hr : rem.Nodup)
    (hb : b ∈ B) :
    (rem.erase b).filter (fun x => !(B.erase b).contains x) =
      rem.filter (fun x => !B.contains x) := by
  rw [hr.erase_eq_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases h : x = b
  · subst h; simp [hb]
  · simp [List.mem_erase_of_ne h, h]

/-- Each arrangement `perm` of the block has an offset `d`. -/
private theorem blkM_bit (k : ℕ) : ∀ (B rem perm : List (Fin p)),
    B.length = k → B.Nodup → rem.Nodup → (∀ b ∈ B, b ∈ rem) → perm.Perm B →
    ∃ d, (∀ rest : List (Fin p), rest.Perm (rem.filter fun x => !B.contains x) →
        (perm ++ rest).Perm rem ∧ lehmerAux (perm ++ rest) = d + lehmerAux rest) ∧
      ∀ q a, q.testBit a = true → (blkM k B rem q).testBit (a + d) = true := by
  induction k with
  | zero =>
    intro B rem perm hk _ _ _ hp
    obtain rfl := List.length_eq_zero_iff.mp hk
    obtain rfl := hp.eq_nil
    have : rem.filter (fun x => !([] : List (Fin p)).contains x) = rem :=
      List.filter_eq_self.mpr (by simp)
    refine ⟨0, fun rest hr => ?_, fun q a h => h⟩
    rw [this] at hr
    exact ⟨hr, (Nat.zero_add _).symm⟩
  | succ k ih =>
    intro B rem perm hk hB hrem hsub hp
    cases perm with
    | nil => rw [← hp.length_eq] at hk; simp at hk
    | cons b perm =>
      have hb : b ∈ B := hp.subset (by simp)
      have hbr : b ∈ rem := hsub b hb
      have hp' : perm.Perm (B.erase b) := (hp.trans (List.perm_cons_erase hb)).cons_inv
      obtain ⟨d, h1, h2⟩ := ih (B.erase b) (rem.erase b) perm
        (by rw [List.length_erase_of_mem hb, hk]; rfl) (hB.erase b) (hrem.erase b)
        (fun c hc => by
          rw [hB.mem_erase_iff] at hc
          exact (List.mem_erase_of_ne hc.1).mpr (hsub c hc.2)) hp'
      rw [filter_erase rem B b hrem hb] at h1
      refine ⟨(rem.countP fun y => decide (y < b)) * fact (rem.length - 1) + d,
        fun rest hr => ?_, fun q a hq => ?_⟩
      · obtain ⟨h3, h4⟩ := h1 rest hr
        have hP : (b :: (perm ++ rest)).Perm rem :=
          (h3.cons b).trans (List.perm_cons_erase hbr).symm
        refine ⟨hP, ?_⟩
        have hlen : (perm ++ rest).length = rem.length - 1 := by
          rw [h3.length_eq, List.length_erase_of_mem hbr]
        have hcnt : (perm ++ rest).countP (fun y => decide (y < b)) =
            rem.countP (fun y => decide (y < b)) := by
          rw [← hP.countP_eq, List.countP_cons]
          simp
        rw [List.cons_append, lehmerAux]
        rw [lehmer_cnt, hcnt, hlen, h4, Nat.add_assoc]
      · rw [blkM, foldl_lor_bit]
        refine Or.inr ⟨b, hb, ?_⟩
        change ((blkM k (B.erase b) (rem.erase b) q) <<< (_ * _)).testBit _ = true
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        have := h2 q a hq
        convert this using 2
        omega

private theorem good_cons {W : List (List (Fin p))} {rem B : List (Fin p)} {q m : Nat}
    (hrem : rem.Nodup) (hB : B.Sublist rem)
    (h : GoodOrd W (rem.filter fun x => !B.contains x) (blkM B.length B rem q) m) :
    GoodOrd (B :: W) rem q m := by
  intro L hL
  simp only [linExts, List.mem_flatMap, List.mem_map] at hL
  obtain ⟨perm, hperm, rest, hrest, rfl⟩ := hL
  rw [List.mem_permutations'] at hperm
  obtain ⟨d, h1, h2⟩ := blkM_bit _ B rem perm rfl (hrem.sublist hB) hrem
    (fun b hb => hB.subset hb) hperm
  obtain ⟨h3, h4⟩ := h rest hrest
  obtain ⟨h5, h6⟩ := h1 rest h3
  refine ⟨h5, fun a ha => ?_⟩
  rw [h6, ← Nat.add_assoc]
  exact h4 _ (h2 q a ha)

private theorem cliques_mono (T : List (Fin p × Fin p)) (rem : List (Fin p)) :
    ∀ (cur : List (Fin p)) (f f' : List (Fin p) → Bool),
      (∀ B, B ≠ [] → B.Sublist (cur.reverse ++ rem) → f' B = true → f B = true) →
      allCliquesF T cur rem f' = true → allCliquesF T cur rem f = true := by
  induction rem with
  | nil =>
    intro cur f f' H h
    cases cur with
    | nil => rfl
    | cons a l => exact H _ (by simp) (by simp) h
  | cons y ys ih =>
    intro cur f f' H h
    simp only [allCliquesF, Bool.and_eq_true] at h ⊢
    refine ⟨ih cur f f' (fun B hB hs => H B hB (hs.trans ?_)) h.1, ?_⟩
    · exact List.Sublist.append_left (List.sublist_cons_self _ _) _
    · have h2 := h.2
      split_ifs at h2 ⊢
      · exact ih (y :: cur) f f' (fun B hB hs => H B hB (by simpa using hs)) h2
      · rfl

private theorem rest_length {rem B : List (Fin p)} {n : ℕ} (hrem : rem.Nodup) (hne : B ≠ [])
    (hB : B.Sublist rem) (hn : rem.length ≤ n + 1) :
    (rem.filter fun x => !B.contains x).length ≤ n := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hne
  have hbr := hB.subset hb
  have hs : (rem.filter fun x => !B.contains x).Sublist (rem.erase b) := by
    rw [hrem.erase_eq_filter]
    refine List.monotone_filter_right _ fun x hx => ?_
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hx
    simpa using fun h : x = b => hx (h ▸ hb)
  have := hs.length_le
  rw [List.length_erase_of_mem hbr] at this
  omega

theorem wom_sound (T : List (Fin p × Fin p)) (fuel : ℕ) :
    ∀ (rem : List (Fin p)) (q : Nat) (f' : List (List (Fin p)) → Nat → Bool)
      (f : List (List (Fin p)) → Bool), rem.Nodup → rem.length ≤ fuel →
      (∀ W m, GoodOrd W rem q m → f' W m = true → f W = true) →
      allWOM T fuel rem q f' = true → allWeakOrdersF T fuel rem f = true := by
  have base : ∀ (rem : List (Fin p)) (q : Nat), rem = [] → GoodOrd [] rem q q := by
    intro rem q hr L hL
    simp only [linExts, List.mem_singleton] at hL
    subst hL hr
    exact ⟨List.Perm.refl _, fun a ha => by simpa [lehmerAux] using ha⟩
  induction fuel with
  | zero =>
    intro rem q f' f _ hlen H h
    exact H [] q (base rem q (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen))) h
  | succ n ih =>
    intro rem q f' f hrem hlen H h
    simp only [allWOM] at h
    simp only [allWeakOrdersF]
    split_ifs at h ⊢ with he
    · exact H [] q (base rem q (List.isEmpty_iff.mp he)) h
    · refine cliques_mono T rem [] _ _ (fun B hne hB hb => ?_) h
      simp only [List.reverse_nil, List.nil_append] at hB
      refine ih _ (blkM B.length B rem q) _ _ (hrem.filter _) (rest_length hrem hne hB hlen)
        (fun W m hg hf => ?_) hb
      exact H _ _ (good_cons hrem hB hg) hf

private theorem okW_of_fast {rMs : List Nat} {m2 m : Nat} {W : List (List (Fin p))}
    {rem : List (Fin p)} (hg : GoodOrd W rem 1 m) (h : fastOK rMs m2 m = true) :
    okW rMs m2 W = true := by
  have key : ∀ M : Nat, Nat.beq (Nat.land m M) m = true →
      ((linExts W).all fun L => Nat.testBit M (lehmerAux L)) = true := by
    intro M hM
    refine List.all_eq_true.mpr fun L hL => ?_
    have e : m &&& M = m := Nat.eq_of_beq_eq_true hM
    have hb : m.testBit (lehmerAux L) = true := by
      simpa using (hg L hL).2 0 (by simp)
    rw [← e, Nat.testBit_and, Bool.and_eq_true] at hb
    exact hb.2
  rw [fastOK, Bool.or_eq_true, List.any_eq_true] at h
  unfold okW
  simp only [Bool.or_eq_true, List.any_eq_true]
  rcases h with ⟨rM, hr, hb⟩ | hb
  · exact Or.inl ⟨rM, hr, key _ hb⟩
  · exact Or.inr (key _ hb)

/-! ### The three shapes of the case files (`weakOrders_split3`) -/

private theorem tail_nodup (a : Fin p) : ((List.finRange p).filter fun x => x != a).Nodup :=
  (List.nodup_finRange p).filter _

private theorem tail_length (a : Fin p) :
    ((List.finRange p).filter fun x => x != a).length ≤ p - 1 := by
  rw [← (List.nodup_finRange p).erase_eq_filter, List.length_erase_of_mem (List.mem_finRange a),
    List.length_finRange]

private theorem good_head (a : Fin p) {W : List (List (Fin p))} {m : Nat}
    (h : GoodOrd W ((List.finRange p).filter fun x => x != a) (blkM 1 [a] (List.finRange p) 1) m) :
    GoodOrd ([a] :: W) (List.finRange p) 1 m := by
  refine good_cons (B := [a]) (List.nodup_finRange p)
    (List.singleton_sublist.mpr (List.mem_finRange a)) ?_
  have : (fun x => !([a].contains x)) = fun x : Fin p => x != a := by
    funext x; rw [Bool.eq_iff_iff]; simp
  rw [this]; exact h

/-- Fast form of the `k = 0` case (first block of length at least 2 with head `a`). -/
def fast0 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p) : Bool :=
  allCliquesF T [] (List.finRange p) fun B =>
    if B.head? == some a && decide (2 ≤ B.length) then
      allWOM T (p - 1) ((List.finRange p).filter fun x => !B.contains x)
        (blkM B.length B (List.finRange p) 1) (fun _ m => fastOK rMs m2 m)
    else true

theorem of_fast0 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p)
    (h : fast0 T rMs m2 a = true) :
    allCliquesF T [] (List.finRange p) (fun B =>
      if B.head? == some a && decide (2 ≤ B.length) then
        allWeakOrdersF T (p - 1) ((List.finRange p).filter fun x => !B.contains x)
          (fun W => okW rMs m2 (B :: W))
      else true) = true := by
  refine cliques_mono T _ [] _ _ (fun B hne hB hb => ?_) h
  simp only [List.reverse_nil, List.nil_append] at hB
  split_ifs at hb ⊢ with hc
  swap
  · rfl
  have hp : 0 < p := Nat.zero_lt_of_lt a.isLt
  refine wom_sound T _ _ _ _ _ ((List.nodup_finRange p).filter _)
    (rest_length (n := p - 1) (List.nodup_finRange p) hne hB
      (by rw [List.length_finRange]; omega)) (fun W m hg hf => ?_) hb
  exact okW_of_fast (good_cons (List.nodup_finRange p) hB hg) hf

/-- Fast form of the `k = 1` case (first block `[a]`, second head below `p / 2`). -/
def fast1 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p) : Bool :=
  allWOM T (p - 1) ((List.finRange p).filter fun x => x != a) (blkM 1 [a] (List.finRange p) 1)
    fun W m =>
      if W.head?.bind List.head? |>.all (fun b => decide (b.val < p / 2)) then fastOK rMs m2 m
      else true

theorem of_fast1 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p)
    (h : fast1 T rMs m2 a = true) :
    allWeakOrdersF T (p - 1) ((List.finRange p).filter fun x => x != a) (fun W =>
      if W.head?.bind List.head? |>.all (fun b => decide (b.val < p / 2)) then
        okW rMs m2 ([a] :: W)
      else true) = true := by
  refine wom_sound T _ _ _ _ _ (tail_nodup a) (tail_length a) (fun W m hg hf => ?_) h
  split_ifs at hf ⊢ with hc
  swap
  · rfl
  exact okW_of_fast (good_head a hg) hf

/-- Fast form of the `k = 2` case (first block `[a]`, second head at least `p / 2`). -/
def fast2 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p) : Bool :=
  allWOM T (p - 1) ((List.finRange p).filter fun x => x != a) (blkM 1 [a] (List.finRange p) 1)
    fun W m =>
      if W.head?.bind List.head? |>.any (fun b => decide (p / 2 ≤ b.val)) then fastOK rMs m2 m
      else true

theorem of_fast2 (T : List (Fin p × Fin p)) (rMs : List Nat) (m2 : Nat) (a : Fin p)
    (h : fast2 T rMs m2 a = true) :
    allWeakOrdersF T (p - 1) ((List.finRange p).filter fun x => x != a) (fun W =>
      if W.head?.bind List.head? |>.any (fun b => decide (p / 2 ≤ b.val)) then
        okW rMs m2 ([a] :: W)
      else true) = true := by
  refine wom_sound T _ _ _ _ _ (tail_nodup a) (tail_length a) (fun W m hg hf => ?_) h
  split_ifs at hf ⊢ with hc
  swap
  · rfl
  exact okW_of_fast (good_head a hg) hf

end Minimality.PL29
