module

public import Minimality.Type29.TriChecks

@[expose] public section

/-!
# Fast kernel form of the type-29 triple order checks

An order `L` of the seven points is encoded once as a bit set of its "lower than" pairs
(`codeOf`: bit `7 i + j` set iff `i` precedes `j`).  Every exclusion, rim clause and GRAM
evidence test is then a single `Nat.land` (GMP accelerated in the kernel).
-/

set_option autoImplicit false

namespace Minimality.PL29

open Minimality.PSVC Minimality.SVC

def seenOf : List (Fin 7) → Nat
  | [] => 0
  | a :: L => Nat.lor (Nat.shiftLeft 1 a.val) (seenOf L)

def codeOf : List (Fin 7) → Nat
  | [] => 0
  | a :: L => Nat.lor (Nat.shiftLeft (seenOf L) (7 * a.val)) (codeOf L)

/-- The mask of a list of atoms `(i, j)`, each meaning `i` is below `j`. -/
def maskOf : List (Fin 7 × Fin 7) → Nat
  | [] => 0
  | p :: l => Nat.lor (Nat.shiftLeft 1 (7 * p.1.val + p.2.val)) (maskOf l)

/-- All atoms of the mask hold. -/
def allM (c m : Nat) : Bool := Nat.beq (Nat.land c m) m

/-- Some atom of the mask holds. -/
def anyM (c m : Nat) : Bool := !Nat.beq (Nat.land c m) 0

private theorem seen_bit (L : List (Fin 7)) (j : Fin 7) :
    (seenOf L).testBit j.val = true ↔ j ∈ L := by
  induction L with
  | nil => simp [seenOf]
  | cons a L ih =>
    change ((1 <<< a.val) ||| seenOf L).testBit j.val = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    simp [Fin.ext_iff, eq_comm]

private theorem seen_lt (L : List (Fin 7)) : seenOf L < 2 ^ 7 := by
  induction L with
  | nil => simp [seenOf]
  | cons a L ih =>
    change ((1 <<< a.val) ||| seenOf L) < 2 ^ 7
    refine Nat.or_lt_two_pow ?_ ih
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by omega) a.isLt

private theorem shift_bit (s : Nat) (hs : s < 2 ^ 7) (a i j : Fin 7) :
    (s <<< (7 * a.val)).testBit (7 * i.val + j.val) = true ↔ i = a ∧ s.testBit j.val = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
  have hj := j.isLt
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 7 * i.val + j.val - 7 * a.val < 7 := by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs
        (Nat.pow_le_pow_right (by omega) (by omega)))] at h2
      exact absurd h2 (by simp)
    have hia : i.val = a.val := by omega
    refine ⟨Fin.ext hia, ?_⟩
    have : 7 * i.val + j.val - 7 * a.val = j.val := by omega
    rwa [this] at h2
  · rintro ⟨rfl, h⟩
    refine ⟨by omega, ?_⟩
    have : 7 * i.val + j.val - 7 * i.val = j.val := by omega
    rwa [this]

theorem code_bit {L : List (Fin 7)} (hL : L.Nodup) {i j : Fin 7} (hi : i ∈ L) (hj : j ∈ L) :
    (codeOf L).testBit (7 * i.val + j.val) = true ↔ rk L i < rk L j := by
  have key : ∀ (L : List (Fin 7)) (i j : Fin 7),
      (codeOf L).testBit (7 * i.val + j.val) = true → i ∈ L ∧ j ∈ L := by
    intro L
    induction L with
    | nil => simp [codeOf]
    | cons a L ih =>
      intro i j h
      change ((seenOf L <<< (7 * a.val)) ||| codeOf L).testBit _ = true at h
      rw [Nat.testBit_or, Bool.or_eq_true, shift_bit _ (seen_lt L), seen_bit] at h
      rcases h with ⟨rfl, h⟩ | h
      · exact ⟨by simp, by simp [h]⟩
      · obtain ⟨h1, h2⟩ := ih i j h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    change ((seenOf L <<< (7 * a.val)) ||| codeOf L).testBit _ = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, shift_bit _ (seen_lt L), seen_bit]
    unfold rk
    rw [List.idxOf_cons, List.idxOf_cons]
    by_cases hia : i = a
    · subst hia
      have hc : ¬ (codeOf L).testBit (7 * i.val + j.val) = true := fun h => ha (key L i j h).1
      by_cases hja : j = i
      · subst hja; simp [ha, hc]
      · have : j ∈ L := by simpa [hja] using hj
        simp [this, hc, Ne.symm hja]
    · have hiL : i ∈ L := by simpa [hia] using hi
      by_cases hja : j = a
      · subst hja
        have hc : ¬ (codeOf L).testBit (7 * i.val + j.val) = true := fun h => ha (key L i j h).2
        simp [hia, hc, Ne.symm hia]
      · have hjL : j ∈ L := by simpa [hja] using hj
        have := ih hL' hiL hjL
        unfold rk at this
        simp [hia, Ne.symm hia, Ne.symm hja, this]

/-- `L` lists all seven points once. -/
structure Full (L : List (Fin 7)) : Prop where
  nodup : L.Nodup
  mem : ∀ i, i ∈ L

private theorem atom {L : List (Fin 7)} (h : Full L) (p : Fin 7 × Fin 7) :
    (codeOf L).testBit (7 * p.1.val + p.2.val) = true ↔ rk L p.1 < rk L p.2 :=
  code_bit h.nodup (h.mem _) (h.mem _)

private theorem mask_bit (l : List (Fin 7 × Fin 7)) (k : Nat) :
    (maskOf l).testBit k = true ↔ ∃ p ∈ l, 7 * p.1.val + p.2.val = k := by
  induction l with
  | nil => simp [maskOf]
  | cons p l ih =>
    change ((1 <<< (7 * p.1.val + p.2.val)) ||| maskOf l).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

private theorem allM_iff {L : List (Fin 7)} (h : Full L) (l : List (Fin 7 × Fin 7)) :
    allM (codeOf L) (maskOf l) = true ↔ ∀ p ∈ l, rk L p.1 < rk L p.2 := by
  unfold allM
  rw [Nat.beq_eq]
  change codeOf L &&& maskOf l = maskOf l ↔ _
  constructor
  · intro e p hp
    have hb : (maskOf l).testBit (7 * p.1.val + p.2.val) = true :=
      (mask_bit l _).mpr ⟨p, hp, rfl⟩
    rw [← e, Nat.testBit_and, Bool.and_eq_true] at hb
    exact (atom h p).mp hb.1
  · intro H
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and]
    cases hb : (maskOf l).testBit k with
    | false => simp
    | true =>
      obtain ⟨p, hp, rfl⟩ := (mask_bit l _).mp hb
      simp [(atom h p).mpr (H p hp)]

private theorem anyM_iff {L : List (Fin 7)} (h : Full L) (l : List (Fin 7 × Fin 7)) :
    anyM (codeOf L) (maskOf l) = true ↔ ∃ p ∈ l, rk L p.1 < rk L p.2 := by
  unfold anyM
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  change ¬ codeOf L &&& maskOf l = 0 ↔ _
  constructor
  · intro e
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero e
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    obtain ⟨p, hp, rfl⟩ := (mask_bit l _).mp hk.2
    exact ⟨p, hp, (atom h p).mp hk.1⟩
  · rintro ⟨p, hp, hlt⟩ e
    have hb : (codeOf L &&& maskOf l).testBit (7 * p.1.val + p.2.val) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(atom h p).mpr hlt, (mask_bit l _).mpr ⟨p, hp, rfl⟩⟩
    rw [e, Nat.zero_testBit] at hb
    exact Bool.false_ne_true hb

/-! ### Compiled forms -/

def negMasks (E : List (List (Fin 7 × Fin 7))) : List Nat :=
  E.filterMap fun d => bif d.isEmpty then none else some (maskOf d)

def posMasks (E : List (List (Fin 7 × Fin 7))) : List Nat :=
  E.filterMap fun d => bif d.isEmpty then none else some (maskOf (d.map Prod.swap))

private theorem negMasks_any {L : List (Fin 7)} (h : Full L) (E : List (List (Fin 7 × Fin 7))) :
    (negMasks E).any (allM (codeOf L)) = E.any (evNeg L) := by
  rw [Bool.eq_iff_iff]
  simp only [negMasks, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨m, ⟨d, hd, hm⟩, ha⟩
    refine ⟨d, hd, ?_⟩
    cases he : d.isEmpty <;> rw [he] at hm <;> simp at hm
    subst hm
    rw [allM_iff h] at ha
    simp only [evNeg, he, Bool.not_false, Bool.true_and, List.all_eq_true, Nat.blt_eq]
    exact ha
  · rintro ⟨d, hd, ha⟩
    simp only [evNeg, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.blt_eq] at ha
    exact ⟨maskOf d, ⟨d, hd, by simp [ha.1]⟩, (allM_iff h d).mpr ha.2⟩

private theorem posMasks_any {L : List (Fin 7)} (h : Full L) (E : List (List (Fin 7 × Fin 7))) :
    (posMasks E).any (allM (codeOf L)) = E.any (evPos L) := by
  rw [Bool.eq_iff_iff]
  simp only [posMasks, List.any_eq_true, List.mem_filterMap]
  have sw : ∀ d : List (Fin 7 × Fin 7), allM (codeOf L) (maskOf (d.map Prod.swap)) = true ↔
      ∀ p ∈ d, rk L p.2 < rk L p.1 := by
    intro d
    rw [allM_iff h]
    exact ⟨fun H p hp => H p.swap (List.mem_map_of_mem hp), fun H p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact H q hq⟩
  constructor
  · rintro ⟨m, ⟨d, hd, hm⟩, ha⟩
    refine ⟨d, hd, ?_⟩
    cases he : d.isEmpty <;> rw [he] at hm <;> simp at hm
    subst hm
    rw [sw] at ha
    simp only [evPos, he, Bool.not_false, Bool.true_and, List.all_eq_true, Nat.blt_eq]
    exact ha
  · rintro ⟨d, hd, ha⟩
    simp only [evPos, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.blt_eq] at ha
    exact ⟨_, ⟨d, hd, by simp [ha.1]⟩, (sw d).mpr ha.2⟩

def sepAtoms (s : Fin 7 → SignType) : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i => (List.finRange 7).filterMap fun j =>
    bif decide (s i = 1) && decide (s j = -1) then some (j, i) else none

def sepMasks (s : Fin 7 → SignType) : List Nat :=
  bif (List.finRange 7).any (fun i => decide (s i = 1)) then [maskOf (sepAtoms s)] else []

private theorem sepMasks_any {L : List (Fin 7)} (h : Full L) (s : Fin 7 → SignType) :
    (sepMasks s).any (allM (codeOf L)) = sepR s L := by
  unfold sepMasks sepR
  cases (List.finRange 7).any (fun i => decide (s i = 1)) with
  | false => simp
  | true =>
    simp only [Bool.cond_true, List.any_cons, List.any_nil, Bool.or_false, Bool.true_and]
    rw [Bool.eq_iff_iff, allM_iff h]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', Nat.blt_eq, sepAtoms, List.mem_flatMap, List.mem_filterMap, true_and]
    constructor
    · intro H i j
      cases hc : (decide (s i = 1) && decide (s j = -1)) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (H (j, i) ⟨i, j, by rw [hc]; rfl⟩)
    · rintro H p ⟨i, j, hp⟩
      cases hc : (decide (s i = 1) && decide (s j = -1)) with
      | false => rw [hc] at hp; simp at hp
      | true =>
        rw [hc] at hp
        obtain rfl : (j, i) = p := by simpa using hp
        rcases H i j with h' | h'
        · rw [hc] at h'; cases h'
        · exact h'

def exclMasks (D : List (Fin 7 → SignType)) (E : List (List (Fin 7 × Fin 7))) : List Nat :=
  (D.flatMap fun s => sepMasks s ++ sepMasks (fun i => -s i)) ++ negMasks E

private theorem exclMasks_any {L : List (Fin 7)} (h : Full L) (D : List (Fin 7 → SignType))
    (E : List (List (Fin 7 × Fin 7))) :
    (exclMasks D E).any (allM (codeOf L)) = exclOK [] D E L := by
  simp only [exclMasks, exclOK, List.any_append, List.any_flatMap, List.any_nil, Bool.false_or,
    negMasks_any h, sepMasks_any h]

def clauseMask (v1 v2 q1 q2 : Fin 7) : Nat := maskOf [(q1, v1), (q2, v1), (q1, v2), (q2, v2)]

private theorem clauseMask_eq {L : List (Fin 7)} (h : Full L) (v1 v2 q1 q2 : Fin 7) :
    anyM (codeOf L) (clauseMask v1 v2 q1 q2) = clauseOK L v1 v2 q1 q2 := by
  rw [Bool.eq_iff_iff, clauseMask, anyM_iff h]
  simp [clauseOK, or_assoc]

def rimMasks {m : ℕ} (ρ : Rim m 7) : List Nat :=
  (List.range ρ.k).flatMap fun (a : ℕ) => (List.range' (a + 1) (ρ.k - (a + 1))).flatMap fun (b : ℕ) =>
    (List.range' (b + 1) (ρ.k - (b + 1))).flatMap fun (c : ℕ) =>
      (List.range' (c + 1) (ρ.k - (c + 1))).flatMap fun (d : ℕ) =>
        [clauseMask (ρ.c b) (ρ.c d) (ρ.c a) (ρ.c c), clauseMask (ρ.c a) (ρ.c c) (ρ.c b) (ρ.c d)]

private theorem rimMasks_all {m : ℕ} {L : List (Fin 7)} (h : Full L) (ρ : Rim m 7) :
    (rimMasks ρ).all (anyM (codeOf L)) = rimOK ρ L := by
  simp only [rimMasks, rimOK, List.all_flatMap, List.all_cons, List.all_nil, Bool.and_true,
    clauseMask_eq h]

/-- `exclOK` or some rim, on the code of an order. -/
def baseF (X : List Nat) (R : List (List Nat)) (c : Nat) : Bool :=
  X.any (allM c) || R.any (fun cl => cl.all (anyM c))

private theorem baseF_eq {m : ℕ} {L : List (Fin 7)} (h : Full L) (D : List (Fin 7 → SignType))
    (E : List (List (Fin 7 × Fin 7))) (R : List (Rim m 7)) :
    baseF (exclMasks D E) (R.map rimMasks) (codeOf L) =
      (exclOK [] D E L || R.any (fun ρ => rimOK ρ L)) := by
  simp only [baseF, exclMasks_any h, List.any_map, Function.comp_def, rimMasks_all h]

def encL : List (Fin 7) → Nat
  | [] => 0
  | a :: l => Nat.add (Nat.succ a.val) (Nat.mul 8 (encL l))

private theorem encL_inj : ∀ l m : List (Fin 7), encL l = encL m → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    change (a.val + 1) + 8 * encL l = (b.val + 1) + 8 * encL m at h
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.ext (show a.val = b.val by omega), encL_inj l m (by omega)]
  | [], b :: m, h => by
    change 0 = (b.val + 1) + 8 * encL m at h
    omega
  | a :: l, [], h => by
    change (a.val + 1) + 8 * encL l = 0 at h
    omega

private theorem full_of_mem (a : Fin 7) {L : List (Fin 7)}
    (hL : L ∈ ((List.finRange 7).erase a).permutations') : Full (a :: L) := by
  have hp : (a :: L).Perm (List.finRange 7) :=
    ((List.mem_permutations'.mp hL).cons a).trans (List.perm_cons_erase (List.mem_finRange a)).symm
  exact ⟨hp.nodup_iff.mpr (List.nodup_finRange 7), fun i => hp.mem_iff.mpr (List.mem_finRange i)⟩

/-! ### The two checks -/

def innerF (X : List Nat) (R : List (List Nat)) (B : List (List (Fin 7))) (L : List (Fin 7)) :
    Bool :=
  baseF X R (codeOf L) || (B.map encL).any (Nat.beq (encL L))

theorem triInnerFast_sound {m : ℕ} (a : Fin 7)
    (D : List (Fin 7 → SignType)) (E : List (List (Fin 7 × Fin 7))) (R : List (SVC.Rim m 7))
    (buckets : Fin 7 → List (List (Fin 7)))
    (h : (((List.finRange 7).erase a).permutations'.all fun L =>
      innerF (exclMasks D E) (R.map rimMasks) (buckets a) (a :: L)) = true) :
    (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D E (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        ((List.finRange 7).flatMap buckets).contains (a :: L)) = true := by
  refine triInnerCheck_sound a D E R buckets (List.all_eq_true.mpr fun L hL => ?_)
  have h1 := List.all_eq_true.mp h L hL
  rw [innerF, baseF_eq (full_of_mem a hL), Bool.or_eq_true] at h1
  rw [Bool.or_eq_true]
  refine h1.imp_right fun h2 => ?_
  obtain ⟨k, hk, he⟩ := List.any_eq_true.mp h2
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hk
  rw [List.contains_iff_mem, encL_inj _ _ (Nat.eq_of_beq_eq_true he)]
  exact hM

def evF (P N : List Nat) (c : Nat) : Bool × Bool := (P.any (allM c), N.any (allM c))

private theorem evF_eq {L : List (Fin 7)} (h : Full L) (E : List (List (Fin 7 × Fin 7))) :
    evF (posMasks E) (negMasks E) (codeOf L) = gramEvidence E L := by
  simp only [evF, gramEvidence, posMasks_any h, negMasks_any h]

def evOKF (PB NB PC NC : List Nat) (V W : TriEvidence) (c : Nat) : Bool :=
  V.all fun v => gramEvidenceConflict v.1 (evF PB NB c) ||
    W.all fun w => gramEvidenceConflict w.1 (evF PC NC c) || gramEvidenceConflict w.2 v.2

def outerF (X : List Nat) (R : List (List Nat)) (PB NB PC NC : List Nat) (V W : TriEvidence)
    (c : Nat) : Bool :=
  baseF X R c || evOKF PB NB PC NC V W c

theorem triOuterFast_sound {m : ℕ} (a : Fin 7)
    (D : List (Fin 7 → SignType)) (R : List (SVC.Rim m 7))
    {EA EB EC : List (List (Fin 7 × Fin 7))} {Bv Bw : List (List (Fin 7))}
    {V W : TriEvidence} (hv : triEvidence EA EC Bv = V) (hw : triEvidence EA EB Bw = W)
    (h : (((List.finRange 7).erase a).permutations'.all fun L =>
      outerF (exclMasks D EA) (R.map rimMasks) (posMasks EB) (negMasks EB)
        (posMasks EC) (negMasks EC) V W (codeOf (a :: L))) = true) :
    (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D EA (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        triOK EA EB EC Bv Bw (a :: L)) = true := by
  refine triOuterCheck_sound a D R hv hw (List.all_eq_true.mpr fun L hL => ?_)
  have h1 := List.all_eq_true.mp h L hL
  have hf := full_of_mem a hL
  simp only [outerF, baseF_eq hf, evOKF, evF_eq hf] at h1
  exact h1

/-! ### Fast form of the evidence lists -/

def fullB (L : List (Fin 7)) : Bool :=
  Nat.beq L.length 7 && Nat.beq (seenOf L) 127

private theorem full_of_fullB {L : List (Fin 7)} (h : fullB L = true) : Full L := by
  simp only [fullB, Bool.and_eq_true] at h
  have hlen : L.length = 7 := Nat.eq_of_beq_eq_true h.1
  have hs : seenOf L = 127 := Nat.eq_of_beq_eq_true h.2
  have hm : ∀ i : Fin 7, i ∈ L := by
    intro i
    rw [← seen_bit, hs]
    revert i
    decide
  have hsub : List.finRange 7 ⊆ L := fun i _ => hm i
  have hp := (List.nodup_finRange 7).subperm hsub
  exact ⟨(hp.perm_of_length_le (by simp [hlen])).nodup_iff.mp (List.nodup_finRange 7), hm⟩

theorem triEvidence_fast {EA E : List (List (Fin 7 × Fin 7))} {B : List (List (Fin 7))}
    {V : TriEvidence} (hB : B.all fullB = true)
    (h : (B.map fun L => (evF (posMasks EA) (negMasks EA) (codeOf L),
      evF (posMasks E) (negMasks E) (codeOf L))).eraseDups = V) :
    triEvidence EA E B = V := by
  rw [← h, triEvidence]
  congr 1
  refine List.map_congr_left fun L hL => ?_
  have hf := full_of_fullB (List.all_eq_true.mp hB L hL)
  rw [evF_eq hf, evF_eq hf]

end Minimality.PL29
