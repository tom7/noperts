module

public import Mathlib.Tactic

@[expose] public section

/-!
# Numbers as lists of digits

`pk b n f` is the number with the `n` digits `f 0`, `f 1`, … in the base `2 ^ b`, the lowest first. Here are the rules for sums, differences and products with a small factor, for
bitwise operations, for lists of lists, and that the number determines its digits.
-/

namespace Compact.Kernel

set_option exponentiation.threshold 100000

/-- The number with the digits `f 0`, …, `f (n - 1)` in the base `2 ^ b`, the lowest first. -/
def pk (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | .succ n, f => Nat.add (Nat.mul (Nat.pow 2 b) (pk b n fun i => f (Nat.succ i))) (f 0)

theorem pk_succ (b n : ℕ) (f : ℕ → ℕ) : pk b (n + 1) f = 2 ^ b * pk b n (fun i => f (i + 1)) + f 0 := rfl

variable {b : ℕ} {f g : ℕ → ℕ}

theorem pk_congr : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i = g i) → pk b n f = pk b n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [pk_succ, pk_succ, h 0 (Nat.succ_pos n), pk_congr fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]

theorem pk_lt : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → pk b n f < 2 ^ (b * n)
  | 0, _, _ => by simp [pk]
  | n + 1, f, h => by
    have h1 := h 0 (Nat.succ_pos n)
    have h3 := pk_lt (f := fun i => f (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    have h4 : 2 ^ (b * (n + 1)) = 2 ^ b * 2 ^ (b * n) := by rw [← pow_add]; congr 1; ring
    rw [pk_succ, h4]
    calc _ < 2 ^ b * pk b n (fun i => f (i + 1)) + 2 ^ b := by omega
      _ = 2 ^ b * (pk b n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem pk_split (n : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ), pk b (m + n) f = pk b m f + 2 ^ (b * m) * pk b n (fun i => f (m + i))
  | 0, f => by simp [pk]
  | m + 1, f => by
    rw [show m + 1 + n = m + n + 1 by ring, pk_succ, pk_succ, pk_split n m, Nat.mul_succ, pow_add]
    have : (fun i => f (m + i + 1)) = fun i => f (m + 1 + i) := funext fun i => by congr 1; ring
    rw [this]; ring

theorem pk_mul (c : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pk b n f * c = pk b n (fun i => f i * c)
  | 0, _ => by simp [pk]
  | n + 1, f => by rw [pk_succ, pk_succ, ← pk_mul c n]; ring

theorem pk_add : ∀ (n : ℕ) (f g : ℕ → ℕ), pk b n f + pk b n g = pk b n (fun i => f i + g i)
  | 0, _, _ => by simp [pk]
  | n + 1, f, g => by rw [pk_succ, pk_succ, pk_succ, ← pk_add n]; ring

theorem pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : pk b n f - pk b n g = pk b n (fun i => f i - g i) := by
  have h1 : pk b n (fun i => f i - g i) + pk b n g = pk b n f := by
    rw [pk_add]; exact pk_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

/-- Digits of digits. -/
theorem pk_nest (m : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pk (b * m) n (fun j => pk b m (fun i => f (m * j + i))) = pk b (m * n) f
  | 0, f => by simp [pk]
  | n + 1, f => by
    rw [pk_succ, show m * (n + 1) = m + m * n by ring, pk_split, ← pk_nest m n]
    have : (fun j => pk b m fun i => f (m * (j + 1) + i)) = fun j => pk b m fun i => f (m + (m * j + i)) :=
      funext fun j => pk_congr fun i _ => by congr 1; ring
    rw [this]; simp only [mul_zero, zero_add]; ring

theorem pk_cast {R : Type*} [CommRing R] : ∀ (n : ℕ) (f : ℕ → ℕ),
    ((pk b n f : ℕ) : R) = ∑ i ∈ Finset.range n, ((2 : R) ^ b) ^ i * (f i : R)
  | 0, _ => by simp [pk]
  | n + 1, f => by
    rw [pk_succ, Finset.sum_range_succ', Nat.cast_add, Nat.cast_mul, pk_cast n, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    · simp

theorem op_step (o : ℕ → ℕ → ℕ) (p : Bool → Bool → Bool) (ho : ∀ x y i, (o x y).testBit i = p (x.testBit i) (y.testBit i))
    (hlt : ∀ x y, x < 2 ^ b → y < 2 ^ b → o x y < 2 ^ b) {x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (X Y : ℕ) :
    o (2 ^ b * X + x) (2 ^ b * Y + y) = 2 ^ b * o X Y + o x y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [ho, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (hlt x y hx hy)]
  split <;> rw [ho]

theorem pk_lor : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → (∀ i < n, g i < 2 ^ b) →
    pk b n f ||| pk b n g = pk b n (fun i => f i ||| g i)
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, f, g, h, h' => by
    rw [pk_succ, pk_succ, pk_succ, ← pk_lor (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => h' (i + 1) (Nat.succ_lt_succ hi))]
    exact op_step (· ||| ·) or (fun _ _ _ => Nat.testBit_or ..) (fun _ _ => Nat.or_lt_two_pow) (h 0 (Nat.succ_pos n)) (h' 0 (Nat.succ_pos n)) _ _

theorem pk_land : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → (∀ i < n, g i < 2 ^ b) →
    pk b n f &&& pk b n g = pk b n (fun i => f i &&& g i)
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, f, g, h, h' => by
    rw [pk_succ, pk_succ, pk_succ, ← pk_land (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => h' (i + 1) (Nat.succ_lt_succ hi))]
    exact op_step (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) (h 0 (Nat.succ_pos n)) (h' 0 (Nat.succ_pos n)) _ _

theorem pk_inj : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → (∀ i < n, g i < 2 ^ b) → pk b n f = pk b n g → ∀ i < n, f i = g i
  | 0, _, _, _, _, _ => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, g, h, h', e => by
    have h1 := h 0 (Nat.succ_pos n)
    have h1' := h' 0 (Nat.succ_pos n)
    rw [pk_succ, pk_succ] at e
    have e1 := congrArg (· % 2 ^ b) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at e1
    rw [e1] at e
    have ih := pk_inj (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => h' (i + 1) (Nat.succ_lt_succ hi))
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (Nat.add_right_cancel e))
    intro i hi
    cases i with
    | zero => exact e1
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- The lower and the upper digits. -/
theorem pk_parts {m n : ℕ} (h : ∀ i < m, f i < 2 ^ b) :
    pk b (m + n) f % 2 ^ (b * m) = pk b m f ∧ pk b (m + n) f >>> (b * m) = pk b n (fun i => f (m + i)) := by
  have h2 := pk_lt h
  rw [pk_split, Nat.shiftRight_eq_div_pow]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2],
    by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, zero_add]⟩

end Compact.Kernel

end
