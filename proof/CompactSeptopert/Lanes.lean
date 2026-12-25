module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import CompactSeptopert.Check

@[expose] public section

/-!
# Numbers as lists of digits

`pk b n f` is the number with the `n` digits `f 0`, `f 1`, … in the base `2 ^ b`, the lowest first. This file has the facts about digits that the
soundness proof of the checker needs: digitwise sums, bitwise operations, the digitwise maximum (`mx_pk`), and the test of all leading binary
digits (`top_digits`).
-/

namespace CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

/-- The number with the digits `f 0`, …, `f (n - 1)`. -/
def pk (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => 2 ^ b * pk b n (fun i => f (i + 1)) + f 0

variable {b : ℕ} {f g : ℕ → ℕ}

theorem pk_congr : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i = g i) → pk b n f = pk b n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [pk, pk, h 0 (Nat.succ_pos n), pk_congr fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]

theorem pk_lt : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → pk b n f < 2 ^ (b * n)
  | 0, _, _ => by simp [pk]
  | n + 1, f, h => by
    have h1 := h 0 (Nat.succ_pos n)
    have h3 := pk_lt (f := fun i => f (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    have h4 : 2 ^ (b * (n + 1)) = 2 ^ b * 2 ^ (b * n) := by rw [← pow_add]; congr 1; ring
    rw [pk, h4]
    calc _ < 2 ^ b * pk b n (fun i => f (i + 1)) + 2 ^ b := by omega
      _ = 2 ^ b * (pk b n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem pk_split (n : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ), pk b (m + n) f = pk b m f + 2 ^ (b * m) * pk b n (fun i => f (m + i))
  | 0, f => by simp [pk]
  | m + 1, f => by
    rw [show m + 1 + n = m + n + 1 by ring, pk, pk, pk_split n m, Nat.mul_succ, pow_add]
    have : (fun i => f (m + i + 1)) = fun i => f (m + 1 + i) := funext fun i => by congr 1; ring
    rw [this]; ring

theorem pk_mul (c : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pk b n f * c = pk b n (fun i => f i * c)
  | 0, _ => by simp [pk]
  | n + 1, f => by rw [pk, pk, ← pk_mul c n]; ring

theorem pk_add : ∀ (n : ℕ) (f g : ℕ → ℕ), pk b n f + pk b n g = pk b n (fun i => f i + g i)
  | 0, _, _ => by simp [pk]
  | n + 1, f, g => by rw [pk, pk, pk, ← pk_add n]; ring

theorem pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : pk b n f - pk b n g = pk b n (fun i => f i - g i) := by
  have h1 : pk b n (fun i => f i - g i) + pk b n g = pk b n f := by
    rw [pk_add]; exact pk_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

/-- Digits of digits. -/
theorem pk_nest (m : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pk (b * m) n (fun j => pk b m (fun i => f (m * j + i))) = pk b (m * n) f
  | 0, f => by simp [pk]
  | n + 1, f => by
    rw [pk, show m * (n + 1) = m + m * n by ring, pk_split, ← pk_nest m n]
    have : (fun j => pk b m fun i => f (m * (j + 1) + i)) = fun j => pk b m fun i => f (m + (m * j + i)) :=
      funext fun j => pk_congr fun i _ => by congr 1; ring
    rw [this]; simp only [mul_zero, zero_add]; ring

theorem pk_cast {R : Type*} [CommRing R] : ∀ (n : ℕ) (f : ℕ → ℕ),
    ((pk b n f : ℕ) : R) = ∑ i ∈ Finset.range n, ((2 : R) ^ b) ^ i * (f i : R)
  | 0, _ => by simp [pk]
  | n + 1, f => by
    rw [pk, Finset.sum_range_succ', Nat.cast_add, Nat.cast_mul, pk_cast n, Finset.mul_sum]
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
    rw [pk, pk, pk, ← pk_lor (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => h' (i + 1) (Nat.succ_lt_succ hi))]
    exact op_step (· ||| ·) or (fun _ _ _ => Nat.testBit_or ..) (fun _ _ => Nat.or_lt_two_pow) (h 0 (Nat.succ_pos n)) (h' 0 (Nat.succ_pos n)) _ _

theorem pk_land : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → (∀ i < n, g i < 2 ^ b) →
    pk b n f &&& pk b n g = pk b n (fun i => f i &&& g i)
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, f, g, h, h' => by
    rw [pk, pk, pk, ← pk_land (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => h' (i + 1) (Nat.succ_lt_succ hi))]
    exact op_step (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) (h 0 (Nat.succ_pos n)) (h' 0 (Nat.succ_pos n)) _ _

theorem pk_inj : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → (∀ i < n, g i < 2 ^ b) → pk b n f = pk b n g → ∀ i < n, f i = g i
  | 0, _, _, _, _, _ => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, g, h, h', e => by
    have h1 := h 0 (Nat.succ_pos n)
    have h1' := h' 0 (Nat.succ_pos n)
    rw [pk, pk] at e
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

/-! ### The digitwise maximum -/

theorem lor_top {x : ℕ} (hx : x < 2 ^ 111) : x ||| 2 ^ 111 = 2 ^ 111 + x := by
  have := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [mul_one] at this
  rw [this, Nat.or_comm]

theorem land_top {x : ℕ} (hx : x < 2 ^ 112) : x &&& 2 ^ 111 = if 2 ^ 111 ≤ x then 2 ^ 111 else 0 := by
  split
  · next h =>
    have e : x = 2 ^ 111 * 1 + (x - 2 ^ 111) := by omega
    have h1 : x - 2 ^ 111 < 2 ^ 111 := by omega
    have := op_step (b := 111) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) h1 (Nat.two_pow_pos 111) 1 1
    simp only [mul_one, add_zero, Nat.and_zero, Nat.and_self] at this
    rw [mul_one] at e
    rw [← e] at this
    exact this
  · next h =>
    have := op_step (b := 111) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy)
      (not_le.mp h) (Nat.two_pow_pos 111) 0 1
    simpa using this

theorem mx_pk {n : ℕ} (hf : ∀ i < n, f i < 2 ^ 111) (hg : ∀ i < n, g i < 2 ^ 111) :
    mx (pk 112 n f) (pk 112 n g) (pk 112 n fun _ => 2 ^ 111) = pk 112 n (fun i => max (f i) (g i)) := by
  have l : ∀ {x : ℕ}, x < 2 ^ 111 → x < 2 ^ 112 := fun h => h.trans (by norm_num)
  have e1 : pk 112 n f ||| pk 112 n (fun _ => 2 ^ 111) = pk 112 n (fun i => 2 ^ 111 + f i) := by
    rw [pk_lor (fun i hi => l (hf i hi)) (fun _ _ => by norm_num)]
    exact pk_congr fun i hi => lor_top (hf i hi)
  have e2 : pk 112 n (fun i => 2 ^ 111 + f i) - pk 112 n g = pk 112 n (fun i => 2 ^ 111 + f i - g i) :=
    pk_sub fun i hi => by have := hg i hi; omega
  have b2 : ∀ i < n, 2 ^ 111 + f i - g i < 2 ^ 112 := fun i hi => by have := hf i hi; omega
  set e : ℕ → ℕ := fun i => if g i ≤ f i then 1 else 0 with he
  have e3 : pk 112 n (fun i => 2 ^ 111 + f i - g i) &&& pk 112 n (fun _ => 2 ^ 111) = pk 112 n (fun i => e i * 2 ^ 111) := by
    rw [pk_land b2 (fun _ _ => by norm_num)]
    refine pk_congr fun i hi => ?_
    have := hf i hi
    have := hg i hi
    rw [land_top (b2 i hi), he]
    dsimp only
    split <;> split <;> omega
  have e4 : pk 112 n (fun i => e i * 2 ^ 111) >>> 111 = pk 112 n e := by
    rw [← pk_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 111)]
  have e5 : pk 112 n (fun i => e i * 2 ^ 111) - pk 112 n e = pk 112 n (fun i => e i * (2 ^ 111 - 1)) := by
    rw [pk_sub fun i _ => Nat.le_mul_of_pos_right _ (by norm_num)]
    exact pk_congr fun i _ => by omega
  have e6 : pk 112 n (fun i => 2 ^ 111 + f i - g i) &&& pk 112 n (fun i => e i * (2 ^ 111 - 1)) = pk 112 n (fun i => f i - g i) := by
    rw [pk_land b2 (fun i _ => by rw [he]; dsimp only; split <;> norm_num)]
    refine pk_congr fun i hi => ?_
    have h1 := hf i hi
    have h2 := hg i hi
    rw [he]
    dsimp only
    split
    · next h =>
      rw [one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.add_sub_assoc h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · next h => rw [zero_mul, Nat.and_zero]; omega
  change pk 112 n g + ((pk 112 n f ||| pk 112 n fun _ => 2 ^ 111) - pk 112 n g &&&
    (((pk 112 n f ||| pk 112 n fun _ => 2 ^ 111) - pk 112 n g &&& pk 112 n fun _ => 2 ^ 111) -
      ((pk 112 n f ||| pk 112 n fun _ => 2 ^ 111) - pk 112 n g &&& pk 112 n fun _ => 2 ^ 111) >>> 111)) = _
  rw [e1, e2, e3, e4, e5, e6, pk_add]
  exact pk_congr fun i _ => by omega

theorem half_pk {m : ℕ} (hf : ∀ i < m + m, f i < 2 ^ 111) :
    half (pk 112 (m + m) f) (112 * m) (pk 112 m fun _ => 2 ^ 111) = pk 112 m (fun i => max (f (m + i)) (f i)) := by
  obtain ⟨h1, h2⟩ := pk_parts (b := 112) (f := f) (m := m) (n := m) fun i hi => (hf i (by omega)).trans (by norm_num)
  show mx (pk 112 (m + m) f >>> (112 * m)) (pk 112 (m + m) f % 2 ^ (112 * m)) _ = _
  rw [h1, h2]
  exact mx_pk (fun i hi => hf _ (by omega)) (fun i hi => hf _ (by omega))

theorem hadd_pk {m : ℕ} (hf : ∀ i < m + m, f i < 2 ^ 112) :
    hadd (pk 112 (m + m) f) (112 * m) = pk 112 m (fun i => f (m + i) + f i) := by
  obtain ⟨h1, h2⟩ := pk_parts (b := 112) (f := f) (m := m) (n := m) fun i hi => hf i (by omega)
  show pk 112 (m + m) f >>> (112 * m) + pk 112 (m + m) f % 2 ^ (112 * m) = _
  rw [h1, h2, pk_add]

/-- Digits `m`, …, `m + n - 1`. -/
theorem pk_mid {m n l : ℕ} (h : ∀ i < m + n, f i < 2 ^ b) :
    pk b (m + (n + l)) f >>> (b * m) % 2 ^ (b * n) = pk b n (fun i => f (m + i)) := by
  rw [(pk_parts fun i hi => h i (by omega)).2]
  exact (pk_parts (f := fun i => f (m + i)) fun i hi => h (m + i) (by omega)).1

/-! ### All leading digits -/

theorem top_digits {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ 112)
    (h : pk 112 n f &&& pk 112 n (fun _ => 2 ^ 111) = pk 112 n fun _ => 2 ^ 111) : ∀ i < n, 2 ^ 111 ≤ f i := by
  rw [pk_land hf (fun _ _ => by norm_num)] at h
  intro i hi
  have := pk_inj (fun i hi => Nat.and_lt_two_pow _ (by norm_num)) (fun _ _ => by norm_num) h i hi
  rw [land_top (hf i hi)] at this
  by_contra hc
  rw [ite_eq_right hc] at this
  norm_num at this

/-! ### Numbers modulo `M1` -/

/-- The base of the digits. -/
abbrev Bz (R : Type*) [CommRing R] : R := (2 : R) ^ 112

theorem M1_eq : M1 = 2 ^ (112 * 32) := by unfold M1 L; rfl

theorem N1_add : N1 + 1 = M1 := by
  unfold N1; exact Nat.sub_add_cancel (M1_eq ▸ Nat.one_le_two_pow)

theorem N1_cast : ((N1 : ℕ) : ZMod M1) = -1 := by
  have h2 := congrArg (Nat.cast : ℕ → ZMod M1) N1_add
  rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- If a number is congruent to a combination of small signed digits, then adding a bias and reducing gives the digits. -/
theorem mod_digits {n T : ℕ} (hn : n ≤ 32) (u : ℕ → ℤ) (β : ℕ) (hu : ∀ i < n, -(β : ℤ) ≤ u i ∧ u i < 2 ^ 112 - β)
    (h : (T : ZMod M1) = ∑ i ∈ Finset.range n, Bz (ZMod M1) ^ i * ((u i + β : ℤ) : ZMod M1)) :
    T % M1 = pk 112 n (fun i => (u i + β).toNat) := by
  have hd : ∀ i < n, (u i + β).toNat < 2 ^ 112 := fun i hi => by have := hu i hi; omega
  have h1 : pk 112 n (fun i => (u i + β).toNat) < M1 := (pk_lt hd).trans_le (by rw [M1_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (T : ZMod M1) = (pk 112 n (fun i => (u i + β).toNat) : ℕ) := by
    rw [h, pk_cast]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hu i (Finset.mem_range.mp hi)
    congr 1
    rw [← Int.cast_natCast (R := ZMod M1), Int.toNat_of_nonneg (by omega)]
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  rwa [Nat.mod_eq_of_lt h1] at this

end CompactSeptopert.Kernel

end
