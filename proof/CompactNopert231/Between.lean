module

public import CompactNopert231.Models
public import CompactNopert231.Solid

@[expose] public section

/-!
# All solids near #231 are between the lists

The coordinates of `verts s` are determined by 36 of them: the images of a seed have the same `z`, and the sums of their `x` and `y` are 0. So the solid is a sum `∑ b i • C i`, where
the `b i` are these coordinates, up to the sign, and the `C i` have entries 0, 1 and -1. The lists are `∑ i, m i • C i + d • C n`, where `m i` is about `2 ^ 40 b i`. The solid is
a combination of them (`sum_eq`), and because of `m` the weights are positive if the seeds `s` are within `10⁻¹³` of the table.
-/

namespace CompactNopert231

open Compact hiding turn verts
open Nopert231
open scoped Matrix

/-- If a sum has the coefficients `b`, it is also a combination of the sums `∑ i, m i • C i + d • C n`. -/
theorem sum_eq {ι : Type*} [Fintype ι] (b m C : ι → ℝ) (d : ℝ) :
    d * (d + ∑ i, m i) * ∑ i, b i * C i = ∑ n, (b n * (d + ∑ i, m i) - m n * ∑ i, b i) * (∑ i, m i * C i + d * C n) := by
  have h : ∀ n, (b n * (d + ∑ i, m i) - m n * ∑ i, b i) * (∑ i, m i * C i + d * C n) =
      b n * ((d + ∑ i, m i) * ∑ i, m i * C i) - m n * ((∑ i, b i) * ∑ i, m i * C i) + (b n * C n) * (d * (d + ∑ i, m i)) - (m n * C n) * (d * ∑ i, b i) := fun n => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-! ### The coordinates

For each seed there are nine coordinates: `x` of the first four images, `y` of these, and `z`. -/

/-- The number of the turns, the seed, and the coordinate. -/
def place (n : Fin 36) : Fin 5 × Fin 4 × Fin 3 :=
  let j := Fin.ofNat 4 (n.val / 9)
  let r := n.val % 9
  if r < 4 then (Fin.ofNat 5 r, j, 0) else if r < 8 then (Fin.ofNat 5 (r - 4), j, 1) else (0, j, 2)

/-- The signs of these coordinates. -/
def signs : List ℤ :=
  [1, -1, -1, 1, 1, 1, -1, -1, 1,
   -1, -1, -1, 1, 1, 1, -1, -1, 1,
   -1, -1, -1, 1, 1, 1, -1, -1, -1,
   1, -1, -1, 1, 1, 1, -1, -1, -1]

def sign (n : Fin 36) : ℤ := signs.getD n 0

theorem sign_sq : ∀ n, sign n * sign n = 1 := by decide +kernel

/-- The coefficient of coordinate `n` in coordinate `i` of vertex `v`. -/
def coefficient (n : Fin 36) (v : Fin 20) (i : Fin 3) : ℤ :=
  let (k, j, i') := place n
  if i ≠ i' ∨ v.val % 4 ≠ j then 0 else if i = 2 ∨ v = index k j then 1 else if 16 ≤ v.val then -1 else 0

/-- The entry of `C n` for coordinate `i` of vertex `j`. -/
def entry (n : Fin 36) (j : Fin 20) (i : Fin 3) : ℤ := sign n * coefficient n j i

/-- Coordinate `n` of the solid. -/
noncomputable def value (s : Fin 4 → ℝ³) (n : Fin 36) : ℝ :=
  coords s (index (place n).1 (place n).2.1) (place n).2.2

/-- Its absolute value, if it has the expected sign. -/
noncomputable def size (s : Fin 4 → ℝ³) (n : Fin 36) : ℝ := sign n * value s n

/-- The images of a seed have the same `z`. -/
theorem coords_z (s : Fin 4 → ℝ³) (k : Fin 5) (j : Fin 4) : coords s (index k j) 2 = coords s (index 0 j) 2 := by
  simp [coords_index, turn]

/-- The sum of the images of a seed is on the axis, because the rotation doesn't change it. -/
theorem sum_coords (s : Fin 4 → ℝ³) (j : Fin 4) : (∑ k, coords s (index k j)) 0 = 0 ∧ (∑ k, coords s (index k j)) 1 = 0 := by
  have h : axisTurn *ᵥ ∑ k, coords s (index k j) = ∑ k, coords s (index k j) := by
    rw [Matrix.mulVec_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) fun k => coords s (index k j))
    rw [coords_index, coords_index, axisTurn_turn]
    rfl
  generalize ∑ k, coords s (index k j) = v at h
  have hτ := tan36_pos
  have hpos := axisTurn_pos
  rw [axisTurn_mulVec, inv_smul_eq_iff₀ hpos.ne'] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h0 h1
  have e : v 0 = tan36 * v 1 := mul_left_cancel₀ (mul_pos two_pos hτ).ne' (by linear_combination h1)
  have e1 : v 1 = 0 := (mul_eq_zero.mp (show (2 * tan36 * (1 + tan36 ^ 2)) * v 1 = 0 by rw [e] at h0; linear_combination -h0)).resolve_left (by positivity)
  exact ⟨by rw [e, e1, mul_zero], e1⟩

/-- The number of coordinate `i` of image `k` of seed `j`. For `z` it is that of the seed. -/
def number (k : Fin 5) (j : Fin 4) (i : Fin 3) : Fin 36 := Fin.ofNat 36 (9 * j.val + if i = 2 then 8 else 4 * i.val + k.val)

theorem coords_eq_sum (s : Fin 4 → ℝ³) (v : Fin 20) (i : Fin 3) : coords s v i = ∑ n, size s n * entry n v i := by
  have h : ∀ n, size s n * entry n v i = value s n * coefficient n v i := fun n => by
    have hs : ((sign n : ℤ) : ℝ) * sign n = 1 := by exact_mod_cast sign_sq n
    unfold size entry; push_cast; linear_combination value s n * coefficient n v i * hs
  simp only [h]
  clear h
  obtain ⟨k, j, rfl⟩ := exists_index v
  have one : ∀ l, ∑ n, value s n * ((if n = l then 1 else 0 : ℤ) : ℝ) = coords s (index (place l).1 (place l).2.1) (place l).2.2 := fun l => by simp [value]
  by_cases hi : i = 2
  · have c : ∀ k j n, coefficient n (index k j) 2 = if n = number 0 j 2 then 1 else 0 := by decide +kernel
    have e : ∀ j, place (number 0 j 2) = (0, j, 2) := by decide +kernel
    simp only [hi, c, one, e, coords_z s k j]
  by_cases hk : k = 4
  · have c : ∀ j n, ∀ i ≠ 2, coefficient n (index 4 j) i = -∑ k : Fin 4, if n = number k.castSucc j i then 1 else 0 := by decide +kernel
    have e : ∀ (k : Fin 4) j, ∀ i ≠ 2, place (number k.castSucc j i) = (k.castSucc, j, i) := by decide +kernel
    have h0 : (∑ k, coords s (index k j)) i = 0 := by
      obtain ⟨hx, hy⟩ := sum_coords s j
      fin_cases i
      exacts [hx, hy, absurd rfl hi]
    rw [Finset.sum_apply] at h0
    have h0 : ∑ k : Fin 4, coords s (index k.castSucc j) i + coords s (index 4 j) i = 0 :=
      (Fin.sum_univ_castSucc fun k : Fin 5 => coords s (index k j) i).symm.trans h0
    simp only [hk, c j _ i hi, Int.cast_neg, Int.cast_sum, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [one, e _ j i hi]
    linarith
  · have c : ∀ k ≠ 4, ∀ j n, ∀ i ≠ 2, coefficient n (index k j) i = if n = number k j i then 1 else 0 := by decide +kernel
    have e : ∀ k ≠ 4, ∀ j, ∀ i ≠ 2, place (number k j i) = (k, j, i) := by decide +kernel
    simp only [c k hk j _ i hi, one, e k hk j i hi]

/-! ### The weights -/

/-- The numbers `m`. -/
def scaled : List ℤ :=
  [46683269849, 578589993371, 404271551304, 328736433980, 623533835211, 237080979641, 477009731707, 531889206800, 621032474797,
   187227150547, 1039396464282, 455155192165, 758095085368, 1032052329317, 140858107287, 944997231422, 724898515581, 329757181006,
   307403047434, 1027247991172, 327471125984, 824859704979, 980231152848, 10550413253, 973710638861, 612336683278, 46323244793,
   63162777258, 609341736906, 439756681430, 337557161002, 661222648409, 264400406323, 497814210661, 572066508595, 838877311125]

def m (n : Fin 36) : ℤ := scaled.getD n 0

/-- The lists are the sums `∑ i, m i • C i + 36 • C n`. -/
theorem lists_eq : ∀ (n : Fin 36) (j : Fin 20) (i : Fin 3), coord i (pick (solid.lists.getD n []) j) = ∑ l, m l * entry l j i + 36 * entry n j i := by
  decide +kernel

/-- The expected value of `size`. -/
def expected (n : Fin 36) : ℚ := sign n * approx (place n).1 (place n).2.1 (place n).2.2

/-- The weights are positive for these values, and also if each coordinate is a little different. -/
theorem weights_pos : ∀ n, 0 < expected n * (36 + ∑ i, m i) - m n * ∑ i, expected i - 142 / 10 ^ 15 * ((36 + ∑ i, m i) + m n * 36) := by
  decide +kernel

section
variable {s : Fin 4 → ℝ³} (hs : ∀ j i, |s j i - seedVertex j i| ≤ 1 / 10 ^ 13)
include hs

theorem size_close (n : Fin 36) : |size s n - expected n| ≤ 142 / 10 ^ 15 := by
  have h : |((sign n : ℤ) : ℝ)| = 1 := by exact_mod_cast (show ∀ n, |sign n| = 1 by decide +kernel) n
  rw [size, expected]
  push_cast
  rw [← mul_sub, abs_mul, h, one_mul]
  exact coords_close hs _ _ _

theorem weight_pos (n : Fin 36) : 0 < size s n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size s i := by
  have h : (0 : ℝ) < expected n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, (expected i : ℝ) - 142 / 10 ^ 15 * ((36 + ∑ i, (m i : ℝ)) + m n * 36) := by
    have h := (Rat.cast_pos (K := ℝ)).mpr (weights_pos n)
    push_cast at h
    exact h
  have hm : ∀ n, 0 ≤ m n := by decide +kernel
  have hm' : ∀ n, (0 : ℝ) ≤ m n := fun n => by exact_mod_cast hm n
  have hM : (0 : ℝ) ≤ 36 + ∑ i, (m i : ℝ) := add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hm' i)
  have h1 : (expected n : ℝ) - 142 / 10 ^ 15 ≤ size s n := by linarith [(abs_le.mp (size_close hs n)).1]
  have h2 : ∑ i, size s i ≤ ∑ i, (expected i : ℝ) + 36 * (142 / 10 ^ 15) := by
    refine (Finset.sum_le_sum fun i _ => show size s i ≤ (expected i : ℝ) + 142 / 10 ^ 15 by linarith [(abs_le.mp (size_close hs i)).2]).trans_eq ?_
    simp [Finset.sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_right h1 hM, mul_le_mul_of_nonneg_left h2 (hm' n)]

/-- **If the seeds are within `10⁻¹³` of the table, the solid is between the lists.** -/
theorem between : solid.Between (coords s) := by
  have hm : (0 : ℤ) < 36 * (36 + ∑ i, m i) := by decide +kernel
  have hm : (0 : ℝ) < 36 * (36 + ∑ i, (m i : ℝ)) := by exact_mod_cast hm
  have hw : ∀ n, 0 < (size s n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size s i) / (36 * (36 + ∑ i, (m i : ℝ))) := fun n => div_pos (weight_pos hs n) hm
  have h : ∀ j : Fin 20, coords s j =
      ∑ n : Fin 36, ((size s n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size s i) / (36 * (36 + ∑ i, (m i : ℝ)))) • vec (pick (solid.lists.getD n []) j) := fun j => by
    funext i
    have e : ∀ n : Fin 36, (coord i (pick (solid.lists.getD n []) j) : ℝ) = ∑ l, (m l : ℝ) * entry l j i + 36 * entry n j i := fun n => by exact_mod_cast lists_eq n j i
    rw [Finset.sum_apply, ← mul_right_inj' hm.ne', coords_eq_sum, sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply, vec_apply, e, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
  exact ⟨_, fun n => (hw n).le, Finset.sum_pos (fun n _ => hw n) ⟨(0 : Fin 36), Finset.mem_univ _⟩, h⟩

end

end CompactNopert231

end
