module

public import CompactNopert231.Models
public import CompactNopert231.Solid

@[expose] public section

/-!
# All models are between the lists

The coordinates of a `C5Model` are determined by 36 of them: the images of a seed have the same `z`, and the sums of their `x` and `y` are 0. So the solid is a sum `∑ b i • C i`, where
the `b i` are these coordinates, up to the sign, and the `C i` have entries 0, 1 and -1. The lists are `∑ i, m i • C i + d • C n`, where `m i` is about `2 ^ 40 b i`. The solid is
a combination of them (`sum_eq`), and because of `m` the weights are positive for all solids near the rational vertices.
-/

namespace CompactNopert231

open Compact Noperts Noperts.Pipeline Nopert231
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

/-- The number of the vertex, and the coordinate. -/
def place (n : Fin 36) : Fin 20 × Fin 3 :=
  let s := n.val / 9
  let r := n.val % 9
  if r < 4 then (Fin.ofNat 20 (4 * r + s), 0) else if r < 8 then (Fin.ofNat 20 (4 * (r - 4) + s), 1) else (Fin.ofNat 20 s, 2)

/-- The sign of the coordinate. -/
def sign (n : Fin 36) : ℤ := if 0 < rationalVertices (place n).1 (place n).2 then 1 else -1

/-- The coefficient of coordinate `n` in coordinate `i` of vertex `j`. -/
def coefficient (n : Fin 36) (j : Fin 20) (i : Fin 3) : ℤ :=
  if i ≠ (place n).2 ∨ j.val % 4 ≠ n.val / 9 then 0 else if i = 2 ∨ j = (place n).1 then 1 else if 16 ≤ j.val then -1 else 0

/-- The entry of `C n` for coordinate `i` of vertex `j`. -/
def entry (n : Fin 36) (j : Fin 20) (i : Fin 3) : ℤ := sign n * coefficient n j i

/-- The absolute value of a coordinate, if it has the expected sign. -/
noncomputable def size (P : C5Model) (n : Fin 36) : ℝ := sign n * coords P (place n).1 (place n).2

theorem coords_vertexIndex (P : C5Model) (k : Fin 5) (s : Fin 4) : coords P (vertexIndex k s) = fivefoldRotation k *ᵥ (P.seed s).ofLp := by
  rw [coords_eq, orbitIndex_vertexIndex, seedIndex_vertexIndex]

/-- The images of a seed have the same `z`. -/
theorem coords_z (P : C5Model) (k : Fin 5) (s : Fin 4) : coords P (vertexIndex k s) 2 = coords P (vertexIndex 0 s) 2 := by
  simp [coords_vertexIndex, fivefoldRotation, Rz_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The sum of the images of a seed is on the axis, because the rotation doesn't change it. -/
theorem sum_coords (P : C5Model) (s : Fin 4) : (∑ k, coords P (vertexIndex k s)) 0 = 0 ∧ (∑ k, coords P (vertexIndex k s)) 1 = 0 := by
  have h : axisTurn *ᵥ ∑ k, coords P (vertexIndex k s) = ∑ k, coords P (vertexIndex k s) := by
    rw [Matrix.mulVec_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Equiv.sum_comp (Equiv.addLeft (1 : Fin 5)) fun k => coords P (vertexIndex k s))
    rw [coords_vertexIndex, coords_vertexIndex, Matrix.mulVec_mulVec, axisTurn_eq, fivefoldRotation_mul]
    rfl
  generalize ∑ k, coords P (vertexIndex k s) = v at h
  have hτ := tan36_pos
  have hpos := axisTurn_pos
  rw [axisTurn_mulVec, inv_smul_eq_iff₀ hpos.ne'] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h0 h1
  have e : v 0 = tan36 * v 1 := mul_left_cancel₀ (mul_pos two_pos hτ).ne' (by linear_combination h1)
  have e1 : v 1 = 0 := (mul_eq_zero.mp (show (2 * tan36 * (1 + tan36 ^ 2)) * v 1 = 0 by rw [e] at h0; linear_combination -h0)).resolve_left (by positivity)
  exact ⟨by rw [e, e1, mul_zero], e1⟩

/-- The number of coordinate `i` of image `k` of seed `s`. For `z` it is that of the seed. -/
def number (k : Fin 5) (s : Fin 4) (i : Fin 3) : Fin 36 := Fin.ofNat 36 (9 * s.val + if i = 2 then 8 else 4 * i.val + k.val)

theorem coords_eq_sum (P : C5Model) (j : Fin 20) (i : Fin 3) : coords P j i = ∑ n, size P n * entry n j i := by
  have hs : ∀ n, ((sign n : ℤ) : ℝ) * sign n = 1 := fun n => by unfold sign; split <;> norm_num
  have h : ∀ n, size P n * entry n j i = coords P (place n).1 (place n).2 * coefficient n j i := fun n => by
    unfold size entry; push_cast; linear_combination coords P (place n).1 (place n).2 * coefficient n j i * hs n
  simp only [h]
  obtain ⟨k, s, rfl⟩ : ∃ k s, j = vertexIndex k s := ⟨orbitIndex j, seedIndex j, by clear h; revert j; decide⟩
  clear h
  have one : ∀ l, ∑ n, coords P (place n).1 (place n).2 * ((if n = l then 1 else 0 : ℤ) : ℝ) = coords P (place l).1 (place l).2 := fun l => by simp
  by_cases hi : i = 2
  · have c : ∀ k s n, coefficient n (vertexIndex k s) 2 = if n = number 0 s 2 then 1 else 0 := by decide +kernel
    have e : ∀ s, place (number 0 s 2) = (vertexIndex 0 s, 2) := by decide +kernel
    simp only [hi, c, one, e, coords_z P k s]
  by_cases hk : k = 4
  · have c : ∀ s n, ∀ i ≠ 2, coefficient n (vertexIndex 4 s) i = -∑ k : Fin 4, if n = number k.castSucc s i then 1 else 0 := by decide +kernel
    have e : ∀ (k : Fin 4) s, ∀ i ≠ 2, place (number k.castSucc s i) = (vertexIndex k.castSucc s, i) := by decide +kernel
    have h0 : (∑ k, coords P (vertexIndex k s)) i = 0 := by
      obtain ⟨hx, hy⟩ := sum_coords P s
      fin_cases i
      exacts [hx, hy, absurd rfl hi]
    rw [Finset.sum_apply] at h0
    have h0 : ∑ k : Fin 4, coords P (vertexIndex k.castSucc s) i + coords P (vertexIndex 4 s) i = 0 :=
      (Fin.sum_univ_castSucc fun k : Fin 5 => coords P (vertexIndex k s) i).symm.trans h0
    simp only [hk, c s _ i hi, Int.cast_neg, Int.cast_sum, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [one, e _ s i hi]
    linarith
  · have c : ∀ k ≠ 4, ∀ s n, ∀ i ≠ 2, coefficient n (vertexIndex k s) i = if n = number k s i then 1 else 0 := by decide +kernel
    have e : ∀ k ≠ 4, ∀ s, ∀ i ≠ 2, place (number k s i) = (vertexIndex k s, i) := by decide +kernel
    simp only [c k hk s _ i hi, one, e k hk s i hi]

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
def expected (n : Fin 36) : ℚ := |rationalVertices (place n).1 (place n).2|

/-- The weights are positive for the rational vertices, and also if each coordinate is a little different. -/
theorem weights_pos : ∀ n, 0 < expected n * (36 + ∑ i, m i) - m n * ∑ i, expected i - 6 / 10 ^ 16 * ((36 + ∑ i, m i) + m n * 36) := by
  decide +kernel

theorem size_close (P : C5Model) (n : Fin 36) : |size P n - expected n| ≤ 6 / 10 ^ 16 := by
  have h : expected n = sign n * rationalVertices (place n).1 (place n).2 := by
    unfold expected sign
    split
    · rw [abs_of_pos ‹_›]; simp
    · rw [abs_of_nonpos (not_lt.mp ‹_›)]; simp
  have hs : |((sign n : ℤ) : ℝ)| = 1 := by unfold sign; split <;> norm_num
  rw [h, size]
  push_cast
  rw [← mul_sub, abs_mul, hs, one_mul]
  exact coords_close P _ _

theorem weight_pos (P : C5Model) (n : Fin 36) : 0 < size P n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size P i := by
  have h : (0 : ℝ) < expected n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, (expected i : ℝ) - 6 / 10 ^ 16 * ((36 + ∑ i, (m i : ℝ)) + m n * 36) := by
    have h := (Rat.cast_pos (K := ℝ)).mpr (weights_pos n)
    push_cast at h
    exact h
  have hm : ∀ n, 0 ≤ m n := by decide +kernel
  have hm' : ∀ n, (0 : ℝ) ≤ m n := fun n => by exact_mod_cast hm n
  have hM : (0 : ℝ) ≤ 36 + ∑ i, (m i : ℝ) := add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hm' i)
  have h1 : (expected n : ℝ) - 6 / 10 ^ 16 ≤ size P n := by linarith [(abs_le.mp (size_close P n)).1]
  have h2 : ∑ i, size P i ≤ ∑ i, (expected i : ℝ) + 36 * (6 / 10 ^ 16) := by
    refine (Finset.sum_le_sum fun i _ => show size P i ≤ (expected i : ℝ) + 6 / 10 ^ 16 by linarith [(abs_le.mp (size_close P i)).2]).trans_eq ?_
    simp [Finset.sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_right h1 hM, mul_le_mul_of_nonneg_left h2 (hm' n)]

/-- **Every `C5Model` is between the lists.** -/
theorem between (P : C5Model) : solid.Between (coords P) := by
  have hm : (0 : ℤ) < 36 * (36 + ∑ i, m i) := by decide +kernel
  have hm : (0 : ℝ) < 36 * (36 + ∑ i, (m i : ℝ)) := by exact_mod_cast hm
  have hw : ∀ n, 0 < (size P n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size P i) / (36 * (36 + ∑ i, (m i : ℝ))) := fun n => div_pos (weight_pos P n) hm
  have h : ∀ j : Fin 20, coords P j =
      ∑ n : Fin 36, ((size P n * (36 + ∑ i, (m i : ℝ)) - m n * ∑ i, size P i) / (36 * (36 + ∑ i, (m i : ℝ)))) • vec (pick (solid.lists.getD n []) j) := fun j => by
    funext i
    have e : ∀ n : Fin 36, (coord i (pick (solid.lists.getD n []) j) : ℝ) = ∑ l, (m l : ℝ) * entry l j i + 36 * entry n j i := fun n => by exact_mod_cast lists_eq n j i
    rw [Finset.sum_apply, ← mul_right_inj' hm.ne', coords_eq_sum, sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply, vec_apply, e, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hm.ne']
  exact ⟨_, fun n => (hw n).le, Finset.sum_pos (fun n _ => hw n) ⟨(0 : Fin 36), Finset.mem_univ _⟩, h⟩

end CompactNopert231

end
