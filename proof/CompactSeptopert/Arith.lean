module

public import CompactSeptopert.Lanes

@[expose] public section

/-!
# The arithmetic of the checker: the last step and the coefficients

Values that belong to the corner views (4), to the corners of the rectangle for `a`, `b` (4) or to both (16) are the digits of one number. Modulo `M1`
such a number is `P4 f`, `PR f` or `P16 f`; these are additive, and a product `PR f * P4 g` is `P16 (f g)`. So the formulas of the checker become the same
formulas for each corner.
-/

namespace CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

/-! ### Constants -/

section
variable {R : Type*} [CommRing R]

theorem L_cast (i : ℕ) : ((L i : ℕ) : R) = Bz R ^ i := by
  unfold L Bz
  show ((2 ^ (112 * i) : ℕ) : R) = _
  push_cast; rw [pow_mul]

theorem X1_cast : ((X1 : ℕ) : R) = Bz R := by unfold X1; rw [L_cast, pow_one]
theorem X2_cast : ((X2 : ℕ) : R) = Bz R ^ 2 := by unfold X2; rw [L_cast]
theorem X3_cast : ((X3 : ℕ) : R) = Bz R ^ 3 := by unfold X3; rw [L_cast]
theorem X4_cast : ((X4 : ℕ) : R) = Bz R ^ 4 := by unfold X4; rw [L_cast]
theorem X8_cast : ((X8 : ℕ) : R) = Bz R ^ 8 := by unfold X8; rw [L_cast]
theorem R1_cast : ((R1 : ℕ) : R) = Bz R ^ 16 := by unfold R1; rw [L_cast]
theorem R2_cast : ((R2 : ℕ) : R) = Bz R ^ 32 := by unfold R2; rw [L_cast]
theorem Y1_cast : ((Y1 : ℕ) : R) = Bz R ^ 48 := by unfold Y1; rw [L_cast]
theorem Y2_cast : ((Y2 : ℕ) : R) = Bz R ^ 96 := by unfold Y2; rw [L_cast]

theorem one4_cast : ((one4 : ℕ) : R) = 1 + Bz R + Bz R ^ 2 + Bz R ^ 3 := by
  unfold one4; push_cast; rw [X1_cast, X2_cast, X3_cast]
theorem oneab_cast : ((oneab : ℕ) : R) = (1 + Bz R ^ 4) * (1 + Bz R ^ 8) := by
  unfold oneab; push_cast; rw [X4_cast, X8_cast]
theorem one16_cast : ((one16 : ℕ) : R) = (1 + Bz R + Bz R ^ 2 + Bz R ^ 3) * ((1 + Bz R ^ 4) * (1 + Bz R ^ 8)) := by
  unfold one16; push_cast; rw [one4_cast, oneab_cast]
end

/-! ### The last step -/

theorem pk16_cast {R : Type*} [CommRing R] (u : ℕ → ℤ) (β : ℕ) (h : ∀ i < 16, -(β : ℤ) ≤ u i) :
    ((pk 112 16 (fun i => (u i + β).toNat) : ℕ) : R) = ∑ i ∈ Finset.range 16, Bz R ^ i * (u i : R) + β * (one16 : ℕ) := by
  have : ((one16 : ℕ) : R) = ∑ i ∈ Finset.range 16, Bz R ^ i := by
    rw [one16_cast]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [this, pk_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := h i (Finset.mem_range.mp hi)
  have e : (((u i + β).toNat : ℕ) : R) = ((u i + β : ℤ) : R) := by
    rw [← Int.cast_natCast (R := R), Int.toNat_of_nonneg (by omega)]
  rw [e]; push_cast; ring

/-- The digits of the last step. -/
def lastVal (t r s : ℕ → ℕ) (ut ur us p2 p3 : ℕ → ℤ) (wa wb : ℕ) (k j i : ℕ) : ℤ :=
  2 * (t j * ut i + r j * ur i + s j * us i) + s j * ((k % 2 : ℕ) * (wa * p2 i) + (k / 2 : ℕ) * (wb * p3 i))

theorem last_spec {T t2 tr r2 Ut Ur Us P2 P3 wa wb m : ℕ} (hm : m ≤ 1) (hT : T + m * ones = TOP) (t r s : ℕ → ℕ)
    (ht : t2 = t 0 + t 1 * R1 + t 2 * R2) (hr : tr = r 0 + r 1 * R1 + r 2 * R2) (hs : r2 = s 0 + s 1 * R1 + s 2 * R2)
    (ut ur us p2 p3 : ℕ → ℤ) (hUt : Ut = pk 112 16 (fun i => (ut i + (2 ^ 78 : ℕ)).toNat)) (hUr : Ur = pk 112 16 (fun i => (ur i + (2 ^ 78 : ℕ)).toNat))
    (hUs : Us = pk 112 16 (fun i => (us i + (2 ^ 78 : ℕ)).toNat)) (hP2 : P2 = pk 112 16 (fun i => (p2 i + (2 ^ 78 : ℕ)).toNat))
    (hP3 : P3 = pk 112 16 (fun i => (p3 i + (2 ^ 78 : ℕ)).toNat))
    (but : ∀ i < 16, |ut i| ≤ 2 ^ 78) (bur : ∀ i < 16, |ur i| ≤ 2 ^ 78) (bus : ∀ i < 16, |us i| ≤ 2 ^ 78)
    (bp2 : ∀ i < 16, |p2 i| ≤ 2 ^ 48) (bp3 : ∀ i < 16, |p3 i| ≤ 2 ^ 48)
    (bt : ∀ j < 3, t j ≤ 2 ^ 29) (br : ∀ j < 3, r j ≤ 2 ^ 29) (bs : ∀ j < 3, s j ≤ 2 ^ 29) (bwa : wa ≤ 2 ^ 30) (bwb : wb ≤ 2 ^ 30)
    (h : last T t2 tr r2 Ut Ur Us P2 P3 wa wb = true) :
    ∀ k < 4, ∀ j < 3, ∀ i < 16, (m : ℤ) ≤ lastVal t r s ut ur us p2 p3 wa wb k j i := by
  have bv : ∀ k < 4, ∀ j < 3, ∀ i < 16, |lastVal t r s ut ur us p2 p3 wa wb k j i| ≤ 2 ^ 110 := by
    intro k hk j hj i hi
    have mm : ∀ {x y X Y : ℤ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun h1 h2 => by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have nn : ∀ {x X : ℕ}, x ≤ X → |(x : ℤ)| ≤ (X : ℤ) := fun h => by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
    have h1 := mm (nn (bt j hj)) (but i hi)
    have h2 := mm (nn (br j hj)) (bur i hi)
    have h3 := mm (nn (bs j hj)) (bus i hi)
    have e : lastVal t r s ut ur us p2 p3 wa wb k j i = 2 * ((t j : ℤ) * ut i) + 2 * ((r j : ℤ) * ur i) + 2 * ((s j : ℤ) * us i) +
      (s j : ℤ) * (((k % 2 : ℕ) : ℤ) * (wa * p2 i)) + (s j : ℤ) * (((k / 2 : ℕ) : ℤ) * (wb * p3 i)) := by unfold lastVal; ring
    rw [e]
    have k1 : k % 2 ≤ 1 := by omega
    have k2 : k / 2 ≤ 1 := by omega
    generalize k % 2 = κ at k1 ⊢
    generalize k / 2 = κ' at k2 ⊢
    have h4 := mm (nn (bs j hj)) (mm (nn k1) (mm (nn bwa) (bp2 i hi)))
    have h5 := mm (nn (bs j hj)) (mm (nn k2) (mm (nn bwb) (bp3 i hi)))
    rw [abs_le] at h1 h2 h3 h4 h5 ⊢
    push_cast at h1 h2 h3 h4 h5
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  set G : ℕ → ℕ := fun l => (2 ^ 111 - m + lastVal t r s ut ur us p2 p3 wa wb (l / 48) (l / 16 % 3) (l % 16)).toNat with hG
  have eG : ∀ l < 192, (G l : ℤ) = 2 ^ 111 - m + lastVal t r s ut ur us p2 p3 wa wb (l / 48) (l / 16 % 3) (l % 16) := by
    intro l hl
    have := abs_le.mp (bv (l / 48) (by omega) (l / 16 % 3) (by omega) (l % 16) (by omega))
    rw [hG]; dsimp only
    rw [Int.toNat_of_nonneg]; have : (m : ℤ) ≤ 1 := by exact_mod_cast hm
    linarith [this]
  have bG : ∀ l < 192, G l < 2 ^ 112 := by
    intro l hl
    have := abs_le.mp (bv (l / 48) (by omega) (l / 16 % 3) (by omega) (l % 16) (by omega))
    have e := eG l hl
    have : (G l : ℤ) < 2 ^ 112 := by rw [e]; have : (0 : ℤ) ≤ m := by positivity
                                     linarith [this]
    exact_mod_cast this
  have lo : ∀ {u : ℕ → ℤ}, (∀ i < 16, |u i| ≤ 2 ^ 78) → ∀ i < 16, -((2 ^ 78 : ℕ) : ℤ) ≤ u i := fun h i hi => by
    have := (abs_le.mp (h i hi)).1; push_cast; exact this
  have w48 : ∀ {u : ℕ → ℤ}, (∀ i < 16, |u i| ≤ 2 ^ 48) → ∀ i < 16, |u i| ≤ 2 ^ 78 := fun h i hi => (h i hi).trans (by norm_num)
  -- the exact identity
  have key : T + (V4 * (t2 * Ut + (tr * Ur + r2 * Us)) + r2 * (P2 * (wa * y1c) + P3 * (wb * y2c))) =
      Be16 * (V4 * (t2 + (tr + r2)) + r2 * (wa * y1c + wb * y2c)) + pk 112 192 G := by
    have hT' : (T : ℤ) = 2 ^ 111 * (ones : ℕ) - m * (ones : ℕ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hT
      unfold TOP at this; push_cast at this; linarith
    have hB : ((Be16 : ℕ) : ℤ) = 2 ^ 78 * (one16 : ℕ) := by unfold Be16; push_cast; norm_num
    have ho : ((ones : ℕ) : ℤ) = (one16 : ℕ) * ((1 + Bz ℤ ^ 16 + Bz ℤ ^ 32) * ((1 + Bz ℤ ^ 48) * (1 + Bz ℤ ^ 96))) := by
      unfold ones; push_cast; rw [R1_cast, R2_cast, Y1_cast, Y2_cast]
    have e1 : pk 112 192 G = pk (112 * 48) 4 (fun k => pk (112 * 16) 3 (fun j => pk 112 16 (fun i => G (48 * k + (16 * j + i))))) := by
      rw [show (192 : ℕ) = 48 * 4 from rfl, ← pk_nest 48 4]
      refine pk_congr fun k _ => ?_
      rw [show (48 : ℕ) = 16 * 3 from rfl, ← pk_nest 16 3]
    have e2 : ∀ k < 4, ∀ j < 3, ((pk 112 16 (fun i => G (48 * k + (16 * j + i))) : ℕ) : ℤ) = (2 ^ 111 - m) * (one16 : ℕ) +
        (2 * (t j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * ut i) + r j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * ur i) + s j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * us i)) +
          s j * ((k % 2 : ℕ) * (wa * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * p2 i)) + (k / 2 : ℕ) * (wb * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * p3 i)))) := by
      intro k hk j hj
      have : ((one16 : ℕ) : ℤ) = ∑ i ∈ Finset.range 16, Bz ℤ ^ i := by
        rw [one16_cast]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      rw [this, pk_cast]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [eG _ (by omega), show (48 * k + (16 * j + i)) / 48 = k by omega, show (48 * k + (16 * j + i)) / 16 % 3 = j by omega,
        show (48 * k + (16 * j + i)) % 16 = i by omega]
      unfold lastVal; ring
    have c1 := pk16_cast (R := ℤ) ut (2 ^ 78) (lo but)
    have c2 := pk16_cast (R := ℤ) ur (2 ^ 78) (lo bur)
    have c3 := pk16_cast (R := ℤ) us (2 ^ 78) (lo bus)
    have c4 := pk16_cast (R := ℤ) p2 (2 ^ 78) (lo (w48 bp2))
    have c5 := pk16_cast (R := ℤ) p3 (2 ^ 78) (lo (w48 bp3))
    rw [← hUt] at c1; rw [← hUr] at c2; rw [← hUs] at c3; rw [← hP2] at c4; rw [← hP3] at c5
    apply Nat.cast_injective (R := ℤ)
    rw [e1, Nat.cast_add, Nat.cast_add _ (pk _ _ _), pk_cast]
    simp only [pk_cast (b := 112 * 16)]
    rw [Finset.sum_congr rfl fun k hk => by rw [Finset.sum_congr rfl fun j hj => by rw [e2 k (Finset.mem_range.mp hk) j (Finset.mem_range.mp hj)]]]
    rw [show ((2 : ℤ) ^ (112 * 48)) = Bz ℤ ^ 48 from pow_mul .., show ((2 : ℤ) ^ (112 * 16)) = Bz ℤ ^ 16 from pow_mul ..]
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * ut i = u1 at c1 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * ur i = u2 at c2 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * us i = u3 at c3 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * p2 i = u4 at c4 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * p3 i = u5 at c5 ⊢
    unfold V4 y1c y2c
    push_cast
    rw [c1, c2, c3, c4, c5, hT', ho, hB, ht, hr, hs]
    push_cast
    rw [R1_cast, R2_cast, Y1_cast, Y2_cast]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    generalize Bz ℤ = B
    generalize (one16 : ℤ) = O
    simp only [show (0 : ℕ) % 2 = 0 from rfl, show (1 : ℕ) % 2 = 1 from rfl, show (2 : ℕ) % 2 = 0 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
      show (0 : ℕ) / 2 = 0 from rfl, show (1 : ℕ) / 2 = 0 from rfl, show (2 : ℕ) / 2 = 1 from rfl, show (3 : ℕ) / 2 = 1 from rfl, Nat.cast_zero, Nat.cast_one]
    ring
  have hb := Nat.eq_of_beq_eq_true h
  have hsub : (T + (V4 * (t2 * Ut + (tr * Ur + r2 * Us)) + r2 * (P2 * (wa * y1c) + P3 * (wb * y2c)))) -
      Be16 * (V4 * (t2 + (tr + r2)) + r2 * (wa * y1c + wb * y2c)) = pk 112 192 G := by rw [key, Nat.add_sub_cancel_left]
  have hTOP : TOP = pk 112 192 (fun _ => 2 ^ 111) := by
    have e1 : pk 112 192 (fun _ => 1) = ones := by unfold ones one16 one4 oneab R1 R2 Y1 Y2 X1 X2 X3 X4 X8 L; decide +kernel
    have := pk_mul (b := 112) (2 ^ 111) 192 (fun _ => 1)
    rw [e1] at this
    unfold TOP; rw [mul_comm, this]
    simp only [one_mul]
  have ht := top_digits (n := 192) (f := G) bG (by
    rw [← hTOP]
    refine Eq.trans ?_ hb.symm
    congr 1
    exact hsub.symm)
  intro k hk j hj i hi
  have h1 := ht (48 * k + (16 * j + i)) (by omega)
  have h2 := eG (48 * k + (16 * j + i)) (by omega)
  rw [show (48 * k + (16 * j + i)) / 48 = k by omega, show (48 * k + (16 * j + i)) / 16 % 3 = j by omega,
        show (48 * k + (16 * j + i)) % 16 = i by omega] at h2
  have h3 : ((2 ^ 111 : ℕ) : ℤ) ≤ G (48 * k + (16 * j + i)) := by exact_mod_cast h1
  push_cast at h3
  linarith

/-! ### Functions on the corners -/

/-- A value for each corner view. -/
def P4 (f : ℕ → ℤ) : ZMod M1 := ∑ v ∈ Finset.range 4, Bz (ZMod M1) ^ v * (f v : ZMod M1)
/-- A value for each corner of the rectangle. -/
def PR (f : ℕ → ℤ) : ZMod M1 := ∑ j ∈ Finset.range 4, Bz (ZMod M1) ^ (4 * j) * (f j : ZMod M1)
/-- A value for each corner of the rectangle and each corner view. -/
def P16 (f : ℕ → ℕ → ℤ) : ZMod M1 := ∑ j ∈ Finset.range 4, ∑ v ∈ Finset.range 4, Bz (ZMod M1) ^ (4 * j) * Bz (ZMod M1) ^ v * (f j v : ZMod M1)

theorem P4_add (f g : ℕ → ℤ) : P4 f + P4 g = P4 fun v => f v + g v := by
  unfold P4; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P4_smul (c : ℤ) (f : ℕ → ℤ) : (c : ZMod M1) * P4 f = P4 fun v => c * f v := by
  unfold P4; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem PR_add (f g : ℕ → ℤ) : PR f + PR g = PR fun v => f v + g v := by
  unfold PR; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem PR_smul (c : ℤ) (f : ℕ → ℤ) : (c : ZMod M1) * PR f = PR fun v => c * f v := by
  unfold PR; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P16_add (f g : ℕ → ℕ → ℤ) : P16 f + P16 g = P16 fun j v => f j v + g j v := by
  unfold P16; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem P16_smul (c : ℤ) (f : ℕ → ℕ → ℤ) : (c : ZMod M1) * P16 f = P16 fun j v => c * f j v := by
  unfold P16; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem PR_mul (f g : ℕ → ℤ) : PR f * P4 g = P16 fun j v => f j * g v := by
  unfold P16 PR P4; simp only [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring

/-- `bi` gives the digits. -/
theorem bi_spec {x : ℕ} {f : ℕ → ℕ → ℤ} (h : (x : ZMod M1) = P16 f) (hf : ∀ j < 4, ∀ v < 4, |f j v| < 2 ^ 78) :
    bi x = pk 112 16 (fun i => (f (i / 4) (i % 4) + (2 ^ 78 : ℕ)).toNat) := by
  refine mod_digits (by norm_num) (fun i => f (i / 4) (i % 4)) (2 ^ 78) (fun i hi => ?_) ?_
  · have := abs_lt.mp (hf (i / 4) (by omega) (i % 4) (by omega))
    push_cast; constructor <;> linarith [this.1, this.2]
  · show ((x + Be16 : ℕ) : ZMod M1) = _
    have hB : ((Be16 : ℕ) : ZMod M1) = 2 ^ 78 * (one16 : ℕ) := by unfold Be16; push_cast; norm_num
    rw [Nat.cast_add, h, hB, one16_cast]
    unfold P16
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    norm_num
    ring

end CompactSeptopert.Kernel

end
