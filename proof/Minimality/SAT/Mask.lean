module

public import Minimality.SAT.Checker

/-!
A second RUP checker for the data of `Minimality.SAT.Checker`, built for the
kernel: a stored clause is a pair of bit masks (variables occurring positively,
negatively) and the assignment is a pair (true, false), so that one hint costs
a few natively evaluated operations on naturals.  Recursion is by recursors.
-/

@[expose] public section
set_option autoImplicit false

namespace Minimality.SAT.Checker

inductive MT where
  | nil : MT
  | cl : Nat → Nat → MT
  | br : MT → MT → MT

noncomputable section

/-- `c P N`, where `P`, `N` are the masks of the clause `c`. -/
def withMasks {α : Type} (c : Cl) (k : Nat → Nat → α) : Nat → Nat → α :=
  List.rec (motive := fun _ => Nat → Nat → α)
    (fun P N => k P N)
    (fun l _ ih P N =>
      Bool.rec (motive := fun _ => α)
        (ih P (Nat.lor N (Nat.shiftLeft 1 (Nat.shiftRight l 1))))
        (ih (Nat.lor P (Nat.shiftLeft 1 (Nat.shiftRight l 1))) N)
        (Nat.beq (Nat.land l 1) 0))
    c

def insM (D : Nat) : MT → Nat → MT → MT :=
  Nat.rec (motive := fun _ => MT → Nat → MT → MT)
    (fun _ _ x => x)
    (fun _ ih t k x =>
      MT.rec (motive := fun _ => MT)
        (Bool.rec (motive := fun _ => MT)
          (MT.br MT.nil (ih MT.nil (Nat.shiftRight k 1) x))
          (MT.br (ih MT.nil (Nat.shiftRight k 1) x) MT.nil)
          (Nat.beq (Nat.land k 1) 0))
        (fun _ _ => Bool.rec (motive := fun _ => MT)
          (MT.br MT.nil (ih MT.nil (Nat.shiftRight k 1) x))
          (MT.br (ih MT.nil (Nat.shiftRight k 1) x) MT.nil)
          (Nat.beq (Nat.land k 1) 0))
        (fun a b _ _ => Bool.rec (motive := fun _ => MT)
          (MT.br a (ih b (Nat.shiftRight k 1) x))
          (MT.br (ih a (Nat.shiftRight k 1) x) b)
          (Nat.beq (Nat.land k 1) 0))
        t)
    D

def getM (D : Nat) : MT → Nat → MT :=
  Nat.rec (motive := fun _ => MT → Nat → MT)
    (fun t _ => t)
    (fun _ ih t k =>
      MT.rec (motive := fun _ => MT) MT.nil (fun _ _ => MT.nil)
        (fun a b _ _ => Bool.rec (motive := fun _ => MT)
          (ih b (Nat.shiftRight k 1)) (ih a (Nat.shiftRight k 1))
          (Nat.beq (Nat.land k 1) 0))
        t)
    D

def mcl (c : Cl) : MT := withMasks c MT.cl 0 0

/-- Follow the hints with `T`/`F` the variables assigned true/false. -/
def goM (D : Nat) (db : MT) (hs : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ _ => false)
    (fun h _ ih T F =>
      MT.rec (motive := fun _ => Bool) false
        (fun P N =>
          let P' := Nat.xor P (Nat.land P F)
          let N' := Nat.xor N (Nat.land N T)
          Bool.rec (motive := fun _ => Bool)
            -- `P'` is not empty: it must be a single variable and `N'` empty
            (Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false (ih (Nat.lor T P') F)
                (Nat.beq (Nat.land P' (Nat.sub P' 1)) 0))
              (Nat.beq N' 0))
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (ih T (Nat.lor F N'))
                (Nat.beq (Nat.land N' (Nat.sub N' 1)) 0))
              true
              (Nat.beq N' 0))
            (Nat.beq P' 0))
        (fun _ _ _ _ => false)
        (getM D db h))
    hs

def allM (D : Nat) (steps : List Step) : MT → Bool :=
  List.rec (motive := fun _ => MT → Bool)
    (fun _ => true)
    (fun s _ ih db =>
      withMasks s.2.1 (fun P N => goM D db s.2.2 N P) 0 0
        && ih (insM D db s.1 (mcl s.2.1)))
    steps

def insAllM (D : Nat) (steps : List Step) : MT → MT :=
  List.rec (motive := fun _ => MT → MT)
    (fun db => db)
    (fun s _ ih db => ih (insM D db s.1 (mcl s.2.1)))
    steps

def loadM (D : Nat) (cs : List Cl) : MT → Nat → MT :=
  List.rec (motive := fun _ => MT → Nat → MT)
    (fun db _ => db)
    (fun c _ ih db k => ih (insM D db k (mcl c)) (Nat.succ k))
    cs

/-- The mask version of `chkChunk`. -/
def chkM (D : Nat) (cnf : List Cl) (pre chunk : List Step) : Bool :=
  allM D chunk (insAllM D pre (loadM D cnf MT.nil 1))

end

/-! ## Soundness -/

/-- The clause with positive variables `P` and negative variables `N` holds. -/
def SatM (ρ : Nat → Bool) (P N : Nat) : Prop :=
  ∃ v, (Nat.testBit P v = true ∧ ρ v = true)
    ∨ (Nat.testBit N v = true ∧ ρ v = false)

def Holds (ρ : Nat → Bool) : MT → Prop
  | .nil => True
  | .cl P N => SatM ρ P N
  | .br a b => Holds ρ a ∧ Holds ρ b

private theorem testBit_shl (v w : Nat) :
    Nat.testBit (Nat.shiftLeft 1 v) w = true ↔ v = w := by
  rw [show Nat.shiftLeft 1 v = 2 ^ v from Nat.one_shiftLeft v,
    Nat.testBit_two_pow]
  simp

private theorem lit_sat (ρ : Nat → Bool) (l : Nat) : Sat ρ l ↔
    (l % 2 = 0 ∧ ρ (l / 2) = true) ∨ (l % 2 = 1 ∧ ρ (l / 2) = false) := by
  unfold Sat
  rcases Nat.mod_two_eq_zero_or_one l with e | e <;> rw [e] <;>
    cases ρ (l / 2) <;> simp

private theorem withMasks_spec (ρ : Nat → Bool) {α : Type} (k : Nat → Nat → α)
    (c : Cl) : ∀ P N, ∃ P' N', withMasks c k P N = k P' N' ∧
      (SatM ρ P' N' ↔ SatM ρ P N ∨ SatCl ρ c) := by
  induction c with
  | nil =>
    intro P N
    exact ⟨P, N, rfl, by simp [SatCl]⟩
  | cons l c ih =>
    intro P N
    have hc : SatCl ρ (l :: c) ↔ Sat ρ l ∨ SatCl ρ c := by
      simp [SatCl]
    have hb : Nat.land l 1 = l % 2 := Nat.and_one_is_mod l
    have hv : Nat.shiftRight l 1 = l / 2 := rfl
    change ∃ P' N', Bool.rec (motive := fun _ => α)
      (withMasks c k P (Nat.lor N (Nat.shiftLeft 1 (Nat.shiftRight l 1))))
      (withMasks c k (Nat.lor P (Nat.shiftLeft 1 (Nat.shiftRight l 1))) N)
      (Nat.beq (Nat.land l 1) 0) = k P' N' ∧ _
    have key : ∀ (M w : Nat),
        Nat.testBit (Nat.lor M (Nat.shiftLeft 1 (l / 2))) w = true ↔
          Nat.testBit M w = true ∨ l / 2 = w := by
      intro M w
      change Nat.testBit (M ||| _) w = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_shl]
    rw [hb, hv]
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · rw [e]
      obtain ⟨P', N', h1, h2⟩ := ih (Nat.lor P (Nat.shiftLeft 1 (l / 2))) N
      refine ⟨P', N', h1, ?_⟩
      have : SatM ρ (Nat.lor P (Nat.shiftLeft 1 (l / 2))) N ↔
          SatM ρ P N ∨ Sat ρ l := by
        rw [lit_sat, e]
        constructor
        · rintro ⟨w, ⟨h, r⟩ | h⟩
          · rcases (key P w).1 h with h | rfl
            · exact Or.inl ⟨w, Or.inl ⟨h, r⟩⟩
            · exact Or.inr (Or.inl ⟨rfl, r⟩)
          · exact Or.inl ⟨w, Or.inr h⟩
        · rintro (⟨w, ⟨h, r⟩ | h⟩ | ⟨_, r⟩ | ⟨h, _⟩)
          · exact ⟨w, Or.inl ⟨(key P w).2 (Or.inl h), r⟩⟩
          · exact ⟨w, Or.inr h⟩
          · exact ⟨_, Or.inl ⟨(key P _).2 (Or.inr rfl), r⟩⟩
          · simp at h
      rw [h2, this, hc, or_assoc]
    · rw [e]
      obtain ⟨P', N', h1, h2⟩ := ih P (Nat.lor N (Nat.shiftLeft 1 (l / 2)))
      refine ⟨P', N', h1, ?_⟩
      have : SatM ρ P (Nat.lor N (Nat.shiftLeft 1 (l / 2))) ↔
          SatM ρ P N ∨ Sat ρ l := by
        rw [lit_sat, e]
        constructor
        · rintro ⟨w, h | ⟨h, r⟩⟩
          · exact Or.inl ⟨w, Or.inl h⟩
          · rcases (key N w).1 h with h | rfl
            · exact Or.inl ⟨w, Or.inr ⟨h, r⟩⟩
            · exact Or.inr (Or.inr ⟨rfl, r⟩)
        · rintro (⟨w, h | ⟨h, r⟩⟩ | ⟨h, _⟩ | ⟨_, r⟩)
          · exact ⟨w, Or.inl h⟩
          · exact ⟨w, Or.inr ⟨(key N w).2 (Or.inl h), r⟩⟩
          · simp at h
          · exact ⟨_, Or.inr ⟨(key N _).2 (Or.inr rfl), r⟩⟩
      rw [h2, this, hc, or_assoc]

private theorem satM_zero (ρ : Nat → Bool) : ¬ SatM ρ 0 0 := by
  simp [SatM]

private theorem mcl_holds (ρ : Nat → Bool) (c : Cl) (h : SatCl ρ c) :
    Holds ρ (mcl c) := by
  obtain ⟨P, N, e, i⟩ := withMasks_spec ρ MT.cl c 0 0
  rw [mcl, e]
  exact i.2 (Or.inr h)

private theorem insM_holds (ρ : Nat → Bool) (D : Nat) : ∀ (t : MT) (k : Nat) (x : MT),
    Holds ρ t → Holds ρ x → Holds ρ (insM D t k x) := by
  induction D with
  | zero => intro t k x _ hx; exact hx
  | succ D ih =>
    intro t k x ht hx
    have hn : Holds ρ MT.nil := trivial
    cases t with
    | nil =>
      change Holds ρ (Bool.rec (motive := fun _ => MT)
        (MT.br MT.nil (insM D MT.nil (Nat.shiftRight k 1) x))
        (MT.br (insM D MT.nil (Nat.shiftRight k 1) x) MT.nil)
        (Nat.beq (Nat.land k 1) 0))
      cases Nat.beq (Nat.land k 1) 0
      · exact ⟨hn, ih _ _ _ hn hx⟩
      · exact ⟨ih _ _ _ hn hx, hn⟩
    | cl P N =>
      change Holds ρ (Bool.rec (motive := fun _ => MT)
        (MT.br MT.nil (insM D MT.nil (Nat.shiftRight k 1) x))
        (MT.br (insM D MT.nil (Nat.shiftRight k 1) x) MT.nil)
        (Nat.beq (Nat.land k 1) 0))
      cases Nat.beq (Nat.land k 1) 0
      · exact ⟨hn, ih _ _ _ hn hx⟩
      · exact ⟨ih _ _ _ hn hx, hn⟩
    | br a b =>
      change Holds ρ (Bool.rec (motive := fun _ => MT)
        (MT.br a (insM D b (Nat.shiftRight k 1) x))
        (MT.br (insM D a (Nat.shiftRight k 1) x) b)
        (Nat.beq (Nat.land k 1) 0))
      cases Nat.beq (Nat.land k 1) 0
      · exact ⟨ht.1, ih _ _ _ ht.2 hx⟩
      · exact ⟨ih _ _ _ ht.1 hx, ht.2⟩

private theorem getM_holds (ρ : Nat → Bool) (D : Nat) : ∀ (t : MT) (k : Nat),
    Holds ρ t → Holds ρ (getM D t k) := by
  induction D with
  | zero => intro t k h; exact h
  | succ D ih =>
    intro t k h
    cases t with
    | nil => trivial
    | cl P N => trivial
    | br a b =>
      change Holds ρ (Bool.rec (motive := fun _ => MT)
        (getM D b (Nat.shiftRight k 1)) (getM D a (Nat.shiftRight k 1))
        (Nat.beq (Nat.land k 1) 0))
      cases Nat.beq (Nat.land k 1) 0
      · exact ih _ _ h.2
      · exact ih _ _ h.1

/-- A number with `x &&& (x - 1) = 0` has at most one bit. -/
private theorem one_bit (v : Nat) : ∀ (w x : Nat), x &&& (x - 1) = 0 →
    x.testBit v = true → x.testBit w = true → v = w := by
  have no : ∀ x i : Nat, x &&& (x - 1) = 0 → x.testBit i = true →
      (x - 1).testBit i = true → False := by
    intro x i h a b
    have := congrArg (fun n => n.testBit i) h
    simp [a, b] at this
  have odd : ∀ x i : Nat, x &&& (x - 1) = 0 → x % 2 = 1 →
      x.testBit i = true → i = 0 := by
    intro x i h e a
    cases i with
    | zero => rfl
    | succ i =>
      refine (no x (i + 1) h a ?_).elim
      rw [Nat.testBit_succ] at a ⊢
      rwa [show (x - 1) / 2 = x / 2 by omega]
  have even : ∀ x : Nat, x &&& (x - 1) = 0 → x % 2 = 0 →
      (x / 2) &&& (x / 2 - 1) = 0 := by
    intro x h e
    have := congrArg (· / 2) h
    simp only [Nat.and_div_two, Nat.zero_div] at this
    rwa [show (x - 1) / 2 = x / 2 - 1 by omega] at this
  induction v with
  | zero =>
    intro w x h a b
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · simp [e] at a
    · exact (odd x w h e b).symm
  | succ v ih =>
    intro w x h a b
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · cases w with
      | zero => simp [e] at b
      | succ w =>
        rw [Nat.testBit_succ] at a b
        rw [ih w (x / 2) (even x h e) a b]
    · exact absurd (odd x _ h e a) (Nat.succ_ne_zero v)

def AsgM (ρ : Nat → Bool) (T F : Nat) : Prop :=
  (∀ v, Nat.testBit T v = true → ρ v = true) ∧
    (∀ v, Nat.testBit F v = true → ρ v = false)

private theorem testBit_diff (P F v : Nat) :
    (Nat.xor P (Nat.land P F)).testBit v = (P.testBit v && !F.testBit v) := by
  change (P ^^^ (P &&& F)).testBit v = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases P.testBit v <;> cases F.testBit v <;> rfl

private theorem goM_sound (ρ : Nat → Bool) (D : Nat) (db : MT) (hdb : Holds ρ db)
    (hs : List Nat) : ∀ T F, AsgM ρ T F → goM D db hs T F = true → False := by
  induction hs with
  | nil => intro T F _ h; exact Bool.false_ne_true h
  | cons h hs ih =>
    intro T F hA hg
    have hc := getM_holds ρ D db h hdb
    simp only [goM] at hg
    change MT.rec (motive := fun _ => Bool) false _ _ (getM D db h) = true at hg
    generalize getM D db h = e at hg hc
    cases e with
    | nil => exact Bool.false_ne_true hg
    | br a b => exact Bool.false_ne_true hg
    | cl P N =>
      dsimp only at hg
      have hP : ∀ v, (Nat.xor P (Nat.land P F)).testBit v = true →
          P.testBit v = true := by
        intro v; rw [testBit_diff]; simp +contextual
      have hN : ∀ v, (Nat.xor N (Nat.land N T)).testBit v = true →
          N.testBit v = true := by
        intro v; rw [testBit_diff]; simp +contextual
      have live : (∃ v, (Nat.xor P (Nat.land P F)).testBit v = true
            ∧ ρ v = true) ∨
          (∃ v, (Nat.xor N (Nat.land N T)).testBit v = true
            ∧ ρ v = false) := by
        obtain ⟨v, ⟨a, r⟩ | ⟨a, r⟩⟩ := hc
        · refine Or.inl ⟨v, ?_, r⟩
          rw [testBit_diff, a]
          cases f : F.testBit v
          · rfl
          · rw [hA.2 v f] at r; exact absurd r Bool.false_ne_true
        · refine Or.inr ⟨v, ?_, r⟩
          rw [testBit_diff, a]
          cases f : T.testBit v
          · rfl
          · rw [hA.1 v f] at r; exact absurd r.symm Bool.false_ne_true
      generalize Nat.xor P (Nat.land P F) = P' at hg live hP
      generalize Nat.xor N (Nat.land N T) = N' at hg live hN
      have single : ∀ x v : Nat, Nat.beq (Nat.land x (Nat.sub x 1)) 0 = true →
          x.testBit v = true → ∀ w, x.testBit w = true → v = w :=
        fun x v e a w b => one_bit v w x (Nat.eq_of_beq_eq_true e) a b
      cases hp : Nat.beq P' 0 with
      | false =>
        rw [hp] at hg
        dsimp only at hg
        cases hn : Nat.beq N' 0 with
        | false => rw [hn] at hg; exact Bool.false_ne_true hg
        | true =>
          rw [hn] at hg
          have hn0 : N' = 0 := Nat.eq_of_beq_eq_true hn
          cases hs1 : Nat.beq (Nat.land P' (Nat.sub P' 1)) 0 with
          | false => rw [hs1] at hg; exact Bool.false_ne_true hg
          | true =>
            rw [hs1] at hg
            obtain ⟨v, a, r⟩ : ∃ v, P'.testBit v = true ∧ ρ v = true := by
              rcases live with h | ⟨v, a, _⟩
              · exact h
              · simp [hn0] at a
            refine ih (Nat.lor T P') F ⟨?_, hA.2⟩ hg
            intro w b
            change (T ||| P').testBit w = true at b
            rw [Nat.testBit_or, Bool.or_eq_true] at b
            rcases b with b | b
            · exact hA.1 w b
            · rw [← single P' v hs1 a w b]; exact r
      | true =>
        rw [hp] at hg
        dsimp only at hg
        have hp0 : P' = 0 := Nat.eq_of_beq_eq_true hp
        have live' : ∃ v, N'.testBit v = true ∧ ρ v = false := by
          rcases live with ⟨v, a, _⟩ | h
          · simp [hp0] at a
          · exact h
        obtain ⟨v, a, r⟩ := live'
        cases hn : Nat.beq N' 0 with
        | true =>
          have hn0 : N' = 0 := Nat.eq_of_beq_eq_true hn
          simp [hn0] at a
        | false =>
          rw [hn] at hg
          dsimp only at hg
          cases hs1 : Nat.beq (Nat.land N' (Nat.sub N' 1)) 0 with
          | false => rw [hs1] at hg; exact Bool.false_ne_true hg
          | true =>
            rw [hs1] at hg
            refine ih T (Nat.lor F N') ⟨hA.1, ?_⟩ hg
            intro w b
            change (F ||| N').testBit w = true at b
            rw [Nat.testBit_or, Bool.or_eq_true] at b
            rcases b with b | b
            · exact hA.2 w b
            · rw [← single N' v hs1 a w b]; exact r

private theorem stepM_sound (ρ : Nat → Bool) (D : Nat) (db : MT) (hdb : Holds ρ db)
    (c : Cl) (hs : List Nat)
    (h : withMasks c (fun P N => goM D db hs N P) 0 0 = true) : SatCl ρ c := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨P, N, e, i⟩ :=
    withMasks_spec ρ (fun P N => goM D db hs N P) c 0 0
  rw [e] at h
  have hu : ¬ SatM ρ P N := fun s =>
    (i.1 s).elim (satM_zero ρ) hc
  refine goM_sound ρ D db hdb hs N P ⟨fun v a => ?_, fun v a => ?_⟩ h
  · cases r : ρ v
    · exact absurd ⟨v, Or.inr ⟨a, r⟩⟩ hu
    · rfl
  · cases r : ρ v
    · rfl
    · exact absurd ⟨v, Or.inl ⟨a, r⟩⟩ hu

private theorem allM_sound (ρ : Nat → Bool) (D : Nat) (steps : List Step) :
    ∀ db, Holds ρ db → allM D steps db = true → ∀ s ∈ steps, SatCl ρ s.2.1 := by
  induction steps with
  | nil => intro db _ _ s hs; simp at hs
  | cons s rest ih =>
    intro db hdb h t ht
    change (withMasks s.2.1 (fun P N => goM D db s.2.2 N P) 0 0
      && allM D rest (insM D db s.1 (mcl s.2.1))) = true at h
    rw [Bool.and_eq_true] at h
    have hsat := stepM_sound ρ D db hdb _ _ h.1
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hsat
    · exact ih _ (insM_holds ρ D _ _ _ hdb (mcl_holds ρ _ hsat)) h.2 t ht

private theorem insAllM_holds (ρ : Nat → Bool) (D : Nat) (steps : List Step) :
    ∀ db, Holds ρ db → (∀ s ∈ steps, SatCl ρ s.2.1) →
      Holds ρ (insAllM D steps db) := by
  induction steps with
  | nil => intro db h _; exact h
  | cons s rest ih =>
    intro db h hs
    exact ih _ (insM_holds ρ D _ _ _ h (mcl_holds ρ _ (hs s List.mem_cons_self)))
      (fun t ht => hs t (List.mem_cons_of_mem _ ht))

private theorem loadM_holds (ρ : Nat → Bool) (D : Nat) (cs : List Cl) :
    ∀ db k, Holds ρ db → (∀ c ∈ cs, SatCl ρ c) →
      Holds ρ (loadM D cs db k) := by
  induction cs with
  | nil => intro db k h _; exact h
  | cons c cs ih =>
    intro db k h hc
    exact ih _ _ (insM_holds ρ D _ _ _ h (mcl_holds ρ _ (hc c List.mem_cons_self)))
      (fun d hd => hc d (List.mem_cons_of_mem _ hd))

/-- As `OKs`, for `chkM`. -/
def OKsM (D : Nat) (cnf : List Cl) : List Step → List (List Step) → Prop
  | _, [] => True
  | pre, c :: cs => chkM D cnf pre c = true ∧ OKsM D cnf (pre ++ c) cs

private theorem OKsM_sound (ρ : Nat → Bool) (D : Nat) (cnf : List Cl)
    (hρ : ∀ c ∈ cnf, SatCl ρ c) :
    ∀ (cs : List (List Step)) (pre : List Step),
    (∀ s ∈ pre, SatCl ρ s.2.1) → OKsM D cnf pre cs →
    (∀ s ∈ (pre ++ cs.flatten), SatCl ρ s.2.1) := by
  intro cs
  induction cs with
  | nil => intro pre hp _; simpa using hp
  | cons c cs ih =>
    intro pre hp h
    have hdb := insAllM_holds ρ D pre _
      (loadM_holds ρ D cnf MT.nil 1 trivial hρ) hp
    have h1 := allM_sound ρ D c _ hdb h.1
    have := ih (pre ++ c) (by
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hp s hs
      · exact h1 s hs) h.2
    simpa [List.append_assoc] using this

theorem chunksM_sound (D : Nat) (cnf : List Cl) (cs : List (List Step))
    (h : OKsM D cnf [] cs)
    (hempty : cs.flatten.any (fun s => s.2.1.isEmpty) = true) :
    ∀ ρ : Nat → Bool, ¬ ∀ c ∈ cnf, SatCl ρ c := by
  intro ρ hρ
  have := OKsM_sound ρ D cnf hρ cs [] (by simp) h
  simp only [List.nil_append] at this
  obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hempty
  obtain ⟨l, hl, _⟩ := this s hs
  cases hc : s.2.1 with
  | nil => rw [hc] at hl; simp at hl
  | cons a b => rw [hc] at he; simp at he

end Minimality.SAT.Checker
