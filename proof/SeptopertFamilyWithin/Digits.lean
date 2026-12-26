module

public import MathlibSubset
public import SeptopertFamilyWithin.Check

/-!
# Numbers as lists of digits

`digitNum b f L` is the number with the digits `f a`, for `a` in the list `L`, in the base `2 ^ b`. The first one is the lowest. If the digits are small, the
operations on numbers work digit by digit.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-! ## Digits in a ring -/

variable {α : Type*}

section
variable {R : Type*} [CommSemiring R] {b : ℕ}

/-- The number with the digits `f a` in the base `2 ^ b`. The first one is the lowest. The digits are natural numbers or integers. -/
def digitNum (b : ℕ) (f : α → R) : List α → R
  | [] => 0
  | a :: L => 2 ^ b * digitNum b f L + f a

theorem digitNum_append {f : α → R} (L' : List α) : ∀ L : List α, digitNum b f (L ++ L') = digitNum b f L + 2 ^ (b * L.length) * digitNum b f L'
  | [] => by simp [digitNum]
  | a :: L => by
    rw [List.cons_append, digitNum, digitNum, digitNum_append L' L, List.length_cons, Nat.mul_succ, pow_add]; ring

theorem digitNum_map {β : Type*} (h : β → R) (k : α → β) : ∀ L : List α, digitNum b h (L.map k) = digitNum b (fun a => h (k a)) L
  | [] => rfl
  | a :: L => by rw [List.map_cons, digitNum, digitNum, digitNum_map h k L]

theorem digitNum_mul {f : α → R} (c : R) : ∀ L : List α, c * digitNum b f L = digitNum b (fun a => c * f a) L
  | [] => by simp [digitNum]
  | a :: L => by rw [digitNum, digitNum, ← digitNum_mul c L]; ring

theorem digitNum_add {f g : α → R} : ∀ L : List α, digitNum b f L + digitNum b g L = digitNum b (fun a => f a + g a) L
  | [] => by simp [digitNum]
  | a :: L => by rw [digitNum, digitNum, digitNum, ← digitNum_add L]; ring
end

/-! ## Natural numbers -/

variable {b : ℕ} {f g : α → ℕ}

theorem digitNum_congr : ∀ {L : List α}, (∀ a ∈ L, f a = g a) → digitNum b f L = digitNum b g L
  | [], _ => rfl
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [digitNum, digitNum, h1, digitNum_congr h2]

theorem digitNum_lt : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → digitNum b f L < 2 ^ (b * L.length)
  | [], _ => by simp [digitNum]
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have h3 := digitNum_lt h2
    have h4 : 2 ^ (b * (a :: L).length) = 2 ^ b * 2 ^ (b * L.length) := by
      rw [← pow_add, List.length_cons]; congr 1; ring
    rw [digitNum, h4]
    calc _ < 2 ^ b * digitNum b f L + 2 ^ b := by omega
      _ = 2 ^ b * (digitNum b f L + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem digitNum_mono : ∀ {L : List α}, (∀ a ∈ L, g a ≤ f a) → digitNum b g L ≤ digitNum b f L
  | [], _ => le_rfl
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [digitNum, digitNum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (digitNum_mono h2)) h1

theorem digitNum_sub {L : List α} (h : ∀ a ∈ L, g a ≤ f a) : digitNum b f L - digitNum b g L = digitNum b (fun a => f a - g a) L := by
  have h1 : digitNum b (fun a => f a - g a) L + digitNum b g L = digitNum b f L := by
    rw [digitNum_add]; exact digitNum_congr fun a ha => Nat.sub_add_cancel (h a ha)
  omega

theorem bitwise_step (o : ℕ → ℕ → ℕ) (p : Bool → Bool → Bool) (ho : ∀ x y i, (o x y).testBit i = p (x.testBit i) (y.testBit i))
    (hlt : ∀ x y, x < 2 ^ b → y < 2 ^ b → o x y < 2 ^ b) {x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (X Y : ℕ) :
    o (2 ^ b * X + x) (2 ^ b * Y + y) = 2 ^ b * o X Y + o x y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [ho, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (hlt x y hx hy)]
  split <;> rw [ho]

theorem digitNum_lor : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → digitNum b f L ||| digitNum b g L = digitNum b (fun a => f a ||| g a) L
  | [], _, _ => by simp [digitNum]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [digitNum, digitNum, digitNum, ← digitNum_lor h2 h2']
    exact bitwise_step (· ||| ·) or (fun _ _ _ => Nat.testBit_or ..) (fun _ _ => Nat.or_lt_two_pow) h1 h1' _ _

theorem digitNum_land : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → digitNum b f L &&& digitNum b g L = digitNum b
    (fun a => f a &&& g a) L
  | [], _, _ => by simp [digitNum]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [digitNum, digitNum, digitNum, ← digitNum_land h2 h2']
    exact bitwise_step (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) h1 h1' _ _

theorem digitNum_xor : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → digitNum b f L ^^^ digitNum b g L = digitNum b (fun a => f a ^^^ g a) L
  | [], _, _ => by simp [digitNum]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [digitNum, digitNum, digitNum, ← digitNum_xor h2 h2']
    exact bitwise_step (· ^^^ ·) xor (fun _ _ _ => Nat.testBit_xor ..) (fun _ _ => Nat.xor_lt_two_pow) h1 h1' _ _

theorem digitNum_inj : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → digitNum b f L = digitNum b g L → ∀ a ∈ L, f a = g a
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | a :: L, h, h', e => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [digitNum, digitNum] at e
    have e1 := congrArg (· % 2 ^ b) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at e1
    rw [e1] at e
    exact List.forall_mem_cons.mpr ⟨e1, digitNum_inj h2 h2' (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (Nat.add_right_cancel e))⟩

theorem digitNum_eq_zero {L : List α} (h : digitNum b f L = 0) : ∀ a ∈ L, f a = 0 := by
  induction L with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons a L ih =>
    rw [digitNum, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h
    exact List.forall_mem_cons.mpr ⟨h.2, ih (h.1.resolve_left (Nat.two_pow_pos b).ne')⟩

theorem digitNum_testBit {j : ℕ} (hj : j < b) : ∀ {L : List α} (_ : ∀ a ∈ L, f a < 2 ^ b) (k : ℕ),
    (digitNum b f L).testBit (b * k + j) = true ↔ ∃ h : k < L.length, (f L[k]).testBit j = true
  | [], _, k => by simp [digitNum]
  | a :: L, h, k => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [digitNum, Nat.testBit_two_pow_mul_add _ h1]
    cases k with
    | zero => simp [hj]
    | succ k =>
      have e : ¬b * (k + 1) + j < b := by rw [Nat.mul_succ]; omega
      have e' : b * (k + 1) + j - b = b * k + j := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right e, e', digitNum_testBit hj h2 k]
      simp

theorem digitNum_split (v : ℕ) (L : List α) (h : ∀ a ∈ L, f a < 2 ^ b) (hv : v ≤ L.length) : digitNum b f L % 2 ^ (b * v) = digitNum b f (L.take v) ∧
    digitNum b f L / 2 ^ (b * v) = digitNum b f (L.drop v) := by
  have h1 := digitNum_append (b := b) (f := f) (L.drop v) (L.take v)
  have h2 := digitNum_lt (L := L.take v) fun a ha => h a (List.mem_of_mem_take ha)
  rw [List.take_append_drop, List.length_take, min_eq_left hv] at h1
  rw [List.length_take, min_eq_left hv] at h2
  rw [h1]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2],
    by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, zero_add]⟩

/-! ## Signed digits -/

/-- If the digits are small and the number has no binary digit 1 at the places `175 + 176 i`, then no digit is negative. -/
theorem digits_nonneg_of_signBits {f : α → ℤ} : ∀ {L : List α} {V : ℕ}, (∀ a ∈ L, |f a| < 2 ^ 175) → (V : ℤ) = digitNum 176 f L →
    V &&& 2 ^ 175 * digitNum 176 (fun _ => 1) L = 0 → ∀ a ∈ L, 0 ≤ f a
  | [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | a :: L, V, h, e, h0 => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [abs_lt] at h1
    have e1 : 2 ^ 175 * digitNum 176 (fun _ : α => 1) (a :: L) = 2 ^ 176 * (2 ^ 175 * digitNum 176 (fun _ : α => 1) L) + 2 ^ 175 := by
      rw [digitNum]; ring
    have h3 : V % 2 ^ 176 < 2 ^ 176 := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [e1, ← Nat.div_add_mod V (2 ^ 176), bitwise_step (b := 176) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..)
      (fun x _ _ hy => Nat.and_lt_two_pow x hy) h3 (by norm_num), Nat.add_eq_zero_iff] at h0
    have h4 : V % 2 ^ 176 < 2 ^ 175 := by
      by_contra H
      have h5 : (V % 2 ^ 176).testBit 175 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp H) h3
      have h6 : (V % 2 ^ 176 &&& 2 ^ 175).testBit 175 = Nat.testBit 0 175 := by rw [h0.2]
      rw [Nat.testBit_and, h5, Nat.testBit_two_pow_self, Nat.zero_testBit] at h6
      exact absurd h6 (by decide)
    rw [digitNum] at e
    have e2 : f a = (V % 2 ^ 176 : ℕ) := by push_cast; omega
    refine List.forall_mem_cons.mpr ⟨by omega, digits_nonneg_of_signBits (V := V / 2 ^ 176) h2 ?_ (by
      have := h0.1; simp only [Nat.mul_eq_zero] at this; exact this.resolve_left (by norm_num))⟩
    push_cast at e2 ⊢
    omega

end NearSept.Within
