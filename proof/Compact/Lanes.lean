module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import Compact.Check

@[expose] public section

/-!
# Operations with many digits at once

The digitwise maximum (`mx_pk`), the test of all leading binary digits (`top_digits`), and digits with a sign, for numbers modulo `M1` (`mod_digits`).
-/

set_option linter.concreteInstances false -- `[Lane]` is a parameter without a type

namespace Compact.Kernel

set_option exponentiation.threshold 100000

/-! ### The digitwise maximum -/

variable [Lane] {f g : ℕ → ℕ}

theorem lor_top {x : ℕ} (hx : x < 2 ^ top) : x ||| 2 ^ top = 2 ^ top + x := by
  have := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [mul_one] at this
  rw [this, Nat.or_comm]

theorem land_top {x : ℕ} (hx : x < 2 ^ (top + 1)) : x &&& 2 ^ top = if 2 ^ top ≤ x then 2 ^ top else 0 := by
  split
  · next h =>
    have e : x = 2 ^ top * 1 + (x - 2 ^ top) := by omega
    have h1 : x - 2 ^ top < 2 ^ top := by omega
    have := op_step (b := top) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) h1 (Nat.two_pow_pos top) 1 1
    simp only [mul_one, add_zero, Nat.and_zero, Nat.and_self] at this
    rw [mul_one] at e
    rw [← e] at this
    exact this
  · next h =>
    have := op_step (b := top) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy)
      (not_le.mp h) (Nat.two_pow_pos top) 0 1
    simpa using this

theorem L_eq (i : ℕ) : L i = 2 ^ ((top + 1) * i) := by unfold L; rfl

theorem top_lt : 2 ^ top < 2 ^ (top + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

theorem mx_pk {n : ℕ} (hf : ∀ i < n, f i < 2 ^ top) (hg : ∀ i < n, g i < 2 ^ top) :
    mx (pk (top + 1) n f) (pk (top + 1) n g) (pk (top + 1) n fun _ => 2 ^ top) = pk (top + 1) n (fun i => max (f i) (g i)) := by
  have l : ∀ {x : ℕ}, x < 2 ^ top → x < 2 ^ (top + 1) := fun h => h.trans top_lt
  have e1 : pk (top + 1) n f ||| pk (top + 1) n (fun _ => 2 ^ top) = pk (top + 1) n (fun i => 2 ^ top + f i) := by
    rw [pk_lor (fun i hi => l (hf i hi)) (fun _ _ => top_lt)]
    exact pk_congr fun i hi => lor_top (hf i hi)
  have e2 : pk (top + 1) n (fun i => 2 ^ top + f i) - pk (top + 1) n g = pk (top + 1) n (fun i => 2 ^ top + f i - g i) :=
    pk_sub fun i hi => by have := hg i hi; omega
  have b2 : ∀ i < n, 2 ^ top + f i - g i < 2 ^ (top + 1) := fun i hi => by have := hf i hi; omega
  set e : ℕ → ℕ := fun i => if g i ≤ f i then 1 else 0 with he
  have e3 : pk (top + 1) n (fun i => 2 ^ top + f i - g i) &&& pk (top + 1) n (fun _ => 2 ^ top) = pk (top + 1) n (fun i => e i * 2 ^ top) := by
    rw [pk_land b2 (fun _ _ => top_lt)]
    refine pk_congr fun i hi => ?_
    have := hf i hi
    have := hg i hi
    rw [land_top (b2 i hi), he]
    dsimp only
    split <;> split <;> omega
  have e4 : pk (top + 1) n (fun i => e i * 2 ^ top) >>> top = pk (top + 1) n e := by
    rw [← pk_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos top)]
  have e5 : pk (top + 1) n (fun i => e i * 2 ^ top) - pk (top + 1) n e = pk (top + 1) n (fun i => e i * (2 ^ top - 1)) := by
    rw [pk_sub fun i _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos top)]
    exact pk_congr fun i _ => (Nat.mul_sub_one _ _).symm
  have e6 : pk (top + 1) n (fun i => 2 ^ top + f i - g i) &&& pk (top + 1) n (fun i => e i * (2 ^ top - 1)) = pk (top + 1) n (fun i => f i - g i) := by
    rw [pk_land b2 (fun i _ => by have := top_lt; rw [he]; dsimp only; split <;> omega)]
    refine pk_congr fun i hi => ?_
    have h1 := hf i hi
    have h2 := hg i hi
    rw [he]
    dsimp only
    split
    · next h =>
      rw [one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.add_sub_assoc h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · next h => rw [zero_mul, Nat.and_zero]; omega
  change pk (top + 1) n g + ((pk (top + 1) n f ||| pk (top + 1) n fun _ => 2 ^ top) - pk (top + 1) n g &&&
    (((pk (top + 1) n f ||| pk (top + 1) n fun _ => 2 ^ top) - pk (top + 1) n g &&& pk (top + 1) n fun _ => 2 ^ top) -
      ((pk (top + 1) n f ||| pk (top + 1) n fun _ => 2 ^ top) - pk (top + 1) n g &&& pk (top + 1) n fun _ => 2 ^ top) >>> top)) = _
  rw [e1, e2, e3, e4, e5, e6, pk_add]
  exact pk_congr fun i _ => by omega

theorem half_pk {m : ℕ} (hf : ∀ i < m + m, f i < 2 ^ top) :
    half (pk (top + 1) (m + m) f) m (pk (top + 1) m fun _ => 2 ^ top) = pk (top + 1) m (fun i => max (f (m + i)) (f i)) := by
  obtain ⟨h1, h2⟩ := pk_parts (b := top + 1) (f := f) (m := m) (n := m) fun i hi => (hf i (by omega)).trans top_lt
  show mx (pk (top + 1) (m + m) f >>> ((top + 1) * m)) (pk (top + 1) (m + m) f % L m) _ = _
  rw [L_eq, h1, h2]
  exact mx_pk (fun i hi => hf _ (by omega)) (fun i hi => hf _ (by omega))

theorem hadd_pk {m : ℕ} (hf : ∀ i < m + m, f i < 2 ^ (top + 1)) :
    hadd (pk (top + 1) (m + m) f) m = pk (top + 1) m (fun i => f (m + i) + f i) := by
  obtain ⟨h1, h2⟩ := pk_parts (b := top + 1) (f := f) (m := m) (n := m) fun i hi => hf i (by omega)
  show pk (top + 1) (m + m) f >>> ((top + 1) * m) + pk (top + 1) (m + m) f % L m = _
  rw [L_eq, h1, h2, pk_add]

/-! ### All leading digits -/

theorem top_digits {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ (top + 1))
    (h : pk (top + 1) n f &&& pk (top + 1) n (fun _ => 2 ^ top) = pk (top + 1) n fun _ => 2 ^ top) : ∀ i < n, 2 ^ top ≤ f i := by
  rw [pk_land hf (fun _ _ => top_lt)] at h
  intro i hi
  have := pk_inj (fun i hi => Nat.and_lt_two_pow _ top_lt) (fun _ _ => top_lt) h i hi
  rw [land_top (hf i hi)] at this
  by_contra hc
  rw [ite_eq_right hc] at this
  exact (Nat.two_pow_pos top).ne this

/-! ### Numbers modulo `M1` -/

/-- The base of the digits. -/
abbrev Bz (R : Type*) [CommRing R] : R := (2 : R) ^ (top + 1)

theorem M1_eq : M1 = 2 ^ ((top + 1) * 44) := by unfold M1; exact L_eq 44

theorem N1_add : N1 + 1 = M1 := by
  unfold N1; exact Nat.sub_add_cancel (M1_eq ▸ Nat.one_le_two_pow)

theorem N1_cast : ((N1 : ℕ) : ZMod M1) = -1 := by
  have h2 := congrArg (Nat.cast : ℕ → ZMod M1) N1_add
  rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- If a number is congruent to a combination of small signed digits, then adding the biases `β` and reducing gives the digits. -/
theorem mod_digits {n T : ℕ} (hn : n ≤ 44) (u : ℕ → ℤ) (β : ℕ → ℕ) (hu : ∀ i < n, -(β i : ℤ) ≤ u i ∧ u i < (2 ^ (top + 1) : ℕ) - β i)
    (h : (T : ZMod M1) = ∑ i ∈ Finset.range n, Bz (ZMod M1) ^ i * ((u i + β i : ℤ) : ZMod M1)) :
    T % M1 = pk (top + 1) n (fun i => (u i + β i).toNat) := by
  have hd : ∀ i < n, (u i + β i).toNat < 2 ^ (top + 1) := fun i hi => by have := hu i hi; omega
  have h1 : pk (top + 1) n (fun i => (u i + β i).toNat) < M1 := (pk_lt hd).trans_le (by rw [M1_eq]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn))
  have h2 : (T : ZMod M1) = (pk (top + 1) n (fun i => (u i + β i).toNat) : ℕ) := by
    rw [h, pk_cast]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hu i (Finset.mem_range.mp hi)
    congr 1
    rw [← Int.cast_natCast (R := ZMod M1), Int.toNat_of_nonneg (by omega)]
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  rwa [Nat.mod_eq_of_lt h1] at this

end Compact.Kernel

end
