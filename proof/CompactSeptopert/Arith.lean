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
theorem R3_cast : ((R3 : ℕ) : R) = Bz R ^ 48 := by unfold R3; rw [L_cast]
theorem R4_cast : ((R4 : ℕ) : R) = Bz R ^ 64 := by unfold R4; rw [L_cast]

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

/-- The digits of the last step: the values of the form for the two ends and the polar form, then `p2` and `p3`. -/
def lastVal (t r s : ℕ → ℕ) (ut ur us p2 p3 : ℕ → ℤ) (j i : ℕ) : ℤ :=
  if j < 3 then t j * ut i + r j * ur i + s j * us i else if j = 3 then p2 i else p3 i

theorem last_spec {t2 tr r2 Ut Ur Us P2 P3 : ℕ} (t r s : ℕ → ℕ)
    (ht : t2 = t 0 + t 1 * R1 + t 2 * R2) (hr : tr = r 0 + r 1 * R1 + r 2 * R2) (hs : r2 = s 0 + s 1 * R1 + s 2 * R2)
    (ut ur us p2 p3 : ℕ → ℤ) (hUt : Ut = pk 112 16 (fun i => (ut i + (2 ^ 78 : ℕ)).toNat)) (hUr : Ur = pk 112 16 (fun i => (ur i + (2 ^ 78 : ℕ)).toNat))
    (hUs : Us = pk 112 16 (fun i => (us i + (2 ^ 78 : ℕ)).toNat)) (hP2 : P2 = pk 112 16 (fun i => (p2 i + (2 ^ 78 : ℕ)).toNat))
    (hP3 : P3 = pk 112 16 (fun i => (p3 i + (2 ^ 78 : ℕ)).toNat))
    (but : ∀ i < 16, |ut i| ≤ 2 ^ 78) (bur : ∀ i < 16, |ur i| ≤ 2 ^ 78) (bus : ∀ i < 16, |us i| ≤ 2 ^ 78)
    (bp2 : ∀ i < 16, |p2 i| ≤ 2 ^ 78) (bp3 : ∀ i < 16, |p3 i| ≤ 2 ^ 78)
    (bt : ∀ j < 3, t j ≤ 2 ^ 29) (br : ∀ j < 3, r j ≤ 2 ^ 29) (bs : ∀ j < 3, s j ≤ 2 ^ 29)
    (h : last t2 tr r2 Ut Ur Us P2 P3 = true) :
    ∀ j < 5, ∀ i < 16, 0 ≤ lastVal t r s ut ur us p2 p3 j i := by
  have bv : ∀ j < 5, ∀ i < 16, |lastVal t r s ut ur us p2 p3 j i| ≤ 2 ^ 110 := by
    intro j hj i hi
    unfold lastVal
    split_ifs with h3
    · have mm : ∀ {x : ℕ} {y : ℤ}, x ≤ 2 ^ 29 → |y| ≤ 2 ^ 78 → |x * y| ≤ 2 ^ 107 := fun {x y} h1 h2 => by
        rw [abs_mul, abs_of_nonneg (by positivity), show (2 : ℤ) ^ 107 = 2 ^ 29 * 2 ^ 78 by norm_num]
        exact mul_le_mul (by exact_mod_cast h1) h2 (abs_nonneg _) (by positivity)
      have h4 := abs_le.mp (mm (bt j h3) (but i hi)); have h5 := abs_le.mp (mm (br j h3) (bur i hi)); have h6 := abs_le.mp (mm (bs j h3) (bus i hi))
      rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
    · exact (bp2 i hi).trans (by norm_num)
    · exact (bp3 i hi).trans (by norm_num)
  set G : ℕ → ℕ := fun l => (2 ^ 111 + lastVal t r s ut ur us p2 p3 (l / 16) (l % 16)).toNat with hG
  have eG : ∀ l < 80, (G l : ℤ) = 2 ^ 111 + lastVal t r s ut ur us p2 p3 (l / 16) (l % 16) := by
    intro l hl
    have := abs_le.mp (bv (l / 16) (by omega) (l % 16) (by omega))
    rw [hG]; dsimp only
    rw [Int.toNat_of_nonneg]
    linarith [this.1]
  have bG : ∀ l < 80, G l < 2 ^ 112 := by
    intro l hl
    have := abs_le.mp (bv (l / 16) (by omega) (l % 16) (by omega))
    have e := eG l hl
    have : (G l : ℤ) < 2 ^ 112 := by rw [e]; linarith [this.2]
    exact_mod_cast this
  have lo : ∀ {u : ℕ → ℤ}, (∀ i < 16, |u i| ≤ 2 ^ 78) → ∀ i < 16, -((2 ^ 78 : ℕ) : ℤ) ≤ u i := fun h i hi => by
    have := (abs_le.mp (h i hi)).1; push_cast; exact this
  -- the exact identity
  have key : TOP + (t2 * Ut + (tr * Ur + (r2 * Us + (R3 * P2 + R4 * P3)))) = Be16 * (t2 + (tr + (r2 + (R3 + R4)))) + pk 112 80 G := by
    have hB : ((Be16 : ℕ) : ℤ) = 2 ^ 78 * (one16 : ℕ) := by unfold Be16; push_cast; norm_num
    have ho : ((one16 : ℕ) : ℤ) = ∑ i ∈ Finset.range 16, Bz ℤ ^ i := by
      rw [one16_cast]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    have e1 : pk 112 80 G = pk (112 * 16) 5 (fun j => pk 112 16 (fun i => G (16 * j + i))) := by
      rw [show (80 : ℕ) = 16 * 5 from rfl, ← pk_nest 16 5]
    have e2 : ∀ j < 5, ((pk 112 16 (fun i => G (16 * j + i)) : ℕ) : ℤ) =
        2 ^ 111 * (one16 : ℕ) + ∑ i ∈ Finset.range 16, Bz ℤ ^ i * lastVal t r s ut ur us p2 p3 j i := by
      intro j hj
      rw [ho, pk_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [eG _ (by omega), show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega]
      ring
    have e3 : ∀ j < 3, ∑ i ∈ Finset.range 16, Bz ℤ ^ i * lastVal t r s ut ur us p2 p3 j i =
        t j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * ut i) + r j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * ur i) + s j * (∑ i ∈ Finset.range 16, Bz ℤ ^ i * us i) := by
      intro j hj
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold lastVal; rw [ite_eq_left hj]; ring
    have c1 := pk16_cast (R := ℤ) ut (2 ^ 78) (lo but)
    have c2 := pk16_cast (R := ℤ) ur (2 ^ 78) (lo bur)
    have c3 := pk16_cast (R := ℤ) us (2 ^ 78) (lo bus)
    have c4 := pk16_cast (R := ℤ) p2 (2 ^ 78) (lo bp2)
    have c5 := pk16_cast (R := ℤ) p3 (2 ^ 78) (lo bp3)
    rw [← hUt] at c1; rw [← hUr] at c2; rw [← hUs] at c3; rw [← hP2] at c4; rw [← hP3] at c5
    apply Nat.cast_injective (R := ℤ)
    rw [e1, Nat.cast_add, Nat.cast_add _ (pk _ _ _), pk_cast, Finset.sum_congr rfl fun j hj => by rw [e2 j (Finset.mem_range.mp hj)],
      show ((2 : ℤ) ^ (112 * 16)) = Bz ℤ ^ 16 from pow_mul ..]
    simp only [Finset.sum_range_succ (n := 4), Finset.sum_range_succ (n := 3), Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1), Finset.sum_range_one,
      e3 0 (by norm_num), e3 1 (by norm_num), e3 2 (by norm_num)]
    simp only [lastVal, show ¬(3 < 3) by norm_num, show ¬(4 < 3) by norm_num, show ¬(4 = 3) by norm_num, ite_true, ite_false]
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * ut i = u1 at c1 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * ur i = u2 at c2 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * us i = u3 at c3 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * p2 i = u4 at c4 ⊢
    generalize ∑ i ∈ Finset.range 16, Bz ℤ ^ i * p3 i = u5 at c5 ⊢
    unfold TOP ones
    push_cast
    rw [c1, c2, c3, c4, c5, hB, ht, hr, hs]
    push_cast
    rw [R1_cast, R2_cast, R3_cast, R4_cast]
    generalize Bz ℤ = B
    generalize (one16 : ℤ) = O
    ring
  have hb := Nat.eq_of_beq_eq_true h
  have hsub : (TOP + (t2 * Ut + (tr * Ur + (r2 * Us + (R3 * P2 + R4 * P3))))) - Be16 * (t2 + (tr + (r2 + (R3 + R4)))) = pk 112 80 G := by
    rw [key, Nat.add_sub_cancel_left]
  have hTOP : TOP = pk 112 80 (fun _ => 2 ^ 111) := by
    have e1 : pk 112 80 (fun _ => 1) = ones := by unfold ones one16 one4 oneab R1 R2 R3 R4 X1 X2 X3 X4 X8 L; decide +kernel
    have := pk_mul (b := 112) (2 ^ 111) 80 (fun _ => 1)
    rw [e1] at this
    unfold TOP; rw [mul_comm, this]
    simp only [one_mul]
  have ht := top_digits (n := 80) (f := G) bG (by
    rw [← hTOP]
    refine Eq.trans ?_ hb.symm
    congr 1
    exact hsub.symm)
  intro j hj i hi
  have h1 := ht (16 * j + i) (by omega)
  have h2 := eG (16 * j + i) (by omega)
  rw [show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega] at h2
  have h3 : ((2 ^ 111 : ℕ) : ℤ) ≤ G (16 * j + i) := by exact_mod_cast h1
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
