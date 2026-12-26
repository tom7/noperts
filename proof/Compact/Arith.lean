module

public import Compact.Lanes

@[expose] public section

/-!
# The arithmetic of the checker: functions on the corners

Values that belong to the corner views (4), to the corners of the box for the rotation (8) or to both (32) are the digits of one number. Modulo `M1` such a number is
`P4 f`, `P8 f` or `P32 f`; these are additive, and a product `P8 f * P4 g` is `P32 (f g)`. So the formulas of the checker become the same formulas for each corner.
`nn_spec`: the test `nn` says that all 32 values are at least 0.
-/

set_option linter.concreteInstances false

namespace Compact.Kernel

theorem natAdd (x y : ℕ) : Nat.add x y = x + y := rfl
theorem natMul (x y : ℕ) : Nat.mul x y = x * y := rfl
theorem natPow (x y : ℕ) : Nat.pow x y = x ^ y := rfl

variable [Lane]

set_option exponentiation.threshold 100000

/-! ### Constants -/

section
variable {R : Type*} [CommRing R]

theorem L_cast (i : ℕ) : ((L i : ℕ) : R) = Bz R ^ i := by
  rw [L_eq]; push_cast; rw [pow_mul]

theorem X1_cast : ((X1 : ℕ) : R) = Bz R := by unfold X1; rw [L_cast, pow_one]
theorem X2_cast : ((X2 : ℕ) : R) = Bz R ^ 2 := by unfold X2; rw [L_cast]
theorem X3_cast : ((X3 : ℕ) : R) = Bz R ^ 3 := by unfold X3; rw [L_cast]
theorem X4_cast : ((X4 : ℕ) : R) = Bz R ^ 4 := by unfold X4; rw [L_cast]
theorem X8_cast : ((X8 : ℕ) : R) = Bz R ^ 8 := by unfold X8; rw [L_cast]
theorem R1_cast : ((R1 : ℕ) : R) = Bz R ^ 16 := by unfold R1; rw [L_cast]

theorem one4_cast : ((one4 : ℕ) : R) = 1 + Bz R + Bz R ^ 2 + Bz R ^ 3 := by
  unfold one4; push_cast; rw [X1_cast, X2_cast, X3_cast]
theorem oneab_cast : ((oneab : ℕ) : R) = (1 + Bz R ^ 4) * (1 + Bz R ^ 8) := by
  unfold oneab; push_cast; rw [X4_cast, X8_cast]
theorem one16_cast : ((one16 : ℕ) : R) = (1 + Bz R + Bz R ^ 2 + Bz R ^ 3) * ((1 + Bz R ^ 4) * (1 + Bz R ^ 8)) := by
  unfold one16; push_cast; rw [one4_cast, oneab_cast]
theorem one8_cast : ((one8 : ℕ) : R) = (1 + Bz R ^ 4) * (1 + Bz R ^ 8) * (1 + Bz R ^ 16) := by
  unfold one8; push_cast; rw [oneab_cast, R1_cast]
end

/-! ### Functions on the corners -/

/-- A value for each corner view. -/
def P4 (f : ℕ → ℤ) : ZMod M1 := ∑ v ∈ Finset.range 4, Bz (ZMod M1) ^ v * (f v : ZMod M1)
/-- A value for each corner of the box for the rotation, or for each contact. -/
def P8 (f : ℕ → ℤ) : ZMod M1 := ∑ s ∈ Finset.range 8, Bz (ZMod M1) ^ (4 * s) * (f s : ZMod M1)
/-- A value for each corner of the box for the rotation and each corner view. -/
def P32 (f : ℕ → ℕ → ℤ) : ZMod M1 := ∑ j ∈ Finset.range 8, ∑ v ∈ Finset.range 4, Bz (ZMod M1) ^ (4 * j) * Bz (ZMod M1) ^ v * (f j v : ZMod M1)

theorem P4_add (f g : ℕ → ℤ) : P4 f + P4 g = P4 fun v => f v + g v := by
  unfold P4; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P4_smul (c : ℤ) (f : ℕ → ℤ) : (c : ZMod M1) * P4 f = P4 fun v => c * f v := by
  unfold P4; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P8_add (f g : ℕ → ℤ) : P8 f + P8 g = P8 fun v => f v + g v := by
  unfold P8; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P8_smul (c : ℤ) (f : ℕ → ℤ) : (c : ZMod M1) * P8 f = P8 fun v => c * f v := by
  unfold P8; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P32_add (f g : ℕ → ℕ → ℤ) : P32 f + P32 g = P32 fun j v => f j v + g j v := by
  unfold P32; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P32_smul (c : ℤ) (f : ℕ → ℕ → ℤ) : (c : ZMod M1) * P32 f = P32 fun j v => c * f j v := by
  unfold P32; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P8_mul (f g : ℕ → ℤ) : P8 f * P4 g = P32 fun j v => f j * g v := by
  unfold P32 P8 P4; simp only [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P32_zero : (0 : ZMod M1) = P32 fun _ _ => 0 := by unfold P32; simp

/-- The number with 32 equal digits. -/
theorem mul_one32 (c : ℕ) : c * one32 = pk (top + 1) 32 fun _ => c := by
  have d : ∀ m, pk (top + 1) (m + m) (fun _ => c) = pk (top + 1) m (fun _ => c) * (1 + L m) := fun m => by
    rw [pk_split, L_eq]; ring
  rw [show (32 : ℕ) = 16 + 16 from rfl, d 16, show (16 : ℕ) = 8 + 8 from rfl, d 8, show (8 : ℕ) = 4 + 4 from rfl, d 4]
  have h : pk (top + 1) 4 (fun _ => c) = c * one4 := by
    simp only [pk_succ, show pk (top + 1) 0 (fun _ => c) = 0 from rfl]
    unfold one4 X1 X2 X3 L
    simp only [natMul, natPow, Nat.succ_eq_add_one, pow_mul]
    ring
  rw [h]
  unfold one32 one16 oneab R1 X4 X8
  ring

theorem T32_eq : T32 = pk (top + 1) 32 fun _ => 2 ^ top := by
  unfold T32; exact mul_one32 _

theorem cast_top : ((2 ^ top : ℕ) : ℤ) = 2 ^ top := by push_cast; rfl

/-- **The test.** -/
theorem nn_spec {x : ℕ} {f : ℕ → ℕ → ℤ} (hx : (x : ZMod M1) = P32 f) (hf : ∀ j < 8, ∀ v < 4, |f j v| < 2 ^ top) (h : nn x = true) :
    ∀ j < 8, ∀ v < 4, 0 ≤ f j v := by
  simp only [← cast_top, abs_lt] at hf
  have hd : (x + T32) % M1 = pk (top + 1) 32 fun k => (f (k / 4) (k % 4) + (2 ^ top : ℕ)).toNat := by
    refine mod_digits (by norm_num) (fun k => f (k / 4) (k % 4)) (fun _ => 2 ^ top) (fun k hk => ?_) ?_
    · have := hf (k / 4) (by omega) (k % 4) (by omega); constructor <;> omega
    · rw [Nat.cast_add, hx, T32_eq, pk_cast]
      unfold P32
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
  have hb := (Nat.eq_of_beq_eq_true h).symm
  rw [show Nat.mod (Nat.add x T32) M1 = (x + T32) % M1 from rfl, hd, T32_eq] at hb
  intro j hj v hv
  have := top_digits (n := 32) (fun k hk => by have := hf (k / 4) (by omega) (k % 4) (by omega); omega) hb (4 * j + v) (by omega)
  rw [show (4 * j + v) / 4 = j by omega, show (4 * j + v) % 4 = v by omega] at this
  have := hf j hj v hv
  omega

end Compact.Kernel

end
