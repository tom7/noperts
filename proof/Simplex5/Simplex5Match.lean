module

public import Simplex5.Simplex5Rows
public import Simplex5.Simplex5Long
public import Simplex5.Simplex5Gaps

/-!
# The majority labels of three vertices

The edges `AC` and `QH` of the inner simplex are nearly horizontal, so their
lifts are long, and each of them determines two majority labels in one outer
triangle. The two pairs have no label in common, hence they lie in different
triangles. The lifts of `C` and `Q` are then closer than the squared length
99/49 of an edge between the triangles.
-/

@[expose] public section

namespace Simplex5

open scoped Matrix

local notation "M5" => Matrix (Fin 5) (Fin 5) ℝ

/-- The majority labels `I, J, K` of the rows `x, y, z` of `A, C, Q`. -/
structure Matched (x y z : Fin 6 → ℝ) (I J K : Fin 6) : Prop where
  ne : I ≠ J
  same : Same I J
  opp : ¬ Same I K
  xI : 1/2 < x I
  yJ : 1/2 < y J
  zK : 1/2 < z K
  long : ‖mean x - mean y‖ ^ 2 ≤ 3 - 3/2 * ((1 - x I) + (1 - y J))
  short : ‖mean y - mean z‖ ^ 2 < 99/49

/-- The common sign of the heights cancels from squared gaps. -/
theorem sign_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a b : ℝ) : (σ * a - σ * b) ^ 2 = (a - b) ^ 2 := by
  rcases hσ with rfl | rfl <;> ring

/-- Majority labels of rows at squared distance at least 3/4 are distinct. -/
theorem ne_of_far {x y : Fin 6 → ℝ} (hx : Row x) (hy : Row y) {i j : Fin 6}
    (xi : 1/2 < x i) (yj : 1/2 < y j) (far : 3/4 ≤ ‖mean x - mean y‖ ^ 2) : i ≠ j := by
  rintro rfl
  -- The bound `3 e²` is strict, since `e < 1/2`.
  have pos : 0 < max (1/4) (max (1 - x i) (1 - y i)) := lt_max_of_lt_left (by norm_num)
  have lt : max (1/4) (max (1 - x i) (1 - y i)) < 1/2 :=
    max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  have b := dist_mean_same hx hy pos ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  nlinarith

/-- The same for misses of at most 2/5, where 12/25 is enough. -/
theorem ne_of_near {x y : Fin 6 → ℝ} (hx : Row x) (hy : Row y) {i j : Fin 6}
    (xi : 1 - x i ≤ 2/5) (yj : 1 - y j ≤ 2/5) (far : 12/25 < ‖mean x - mean y‖ ^ 2) : i ≠ j := by
  rintro rfl
  have b := dist_mean_same hx hy (by norm_num) xi yj
  norm_num at b far
  linarith

/-- The misses for a squared height gap of at most 18/25. -/
theorem miss_le {e g N : ℝ} (half : e < 1/2) (low : 3 - g ≤ N) (up : N ≤ 3 - 3 * e * (1 - e))
    (gap : g ≤ 18/25) : e ≤ 2/5 := by
  by_contra h
  nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (by linarith : 0 < 3/5 - e)]

/-- Two disjoint pairs, each in one triangle. -/
theorem not_same_of_disjoint {i j k l : Fin 6} (ij : i ≠ j) (kl : k ≠ l) (sij : Same i j)
    (skl : Same k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) : ¬ Same i k := by
  unfold Same at *
  omega

theorem exists_matched {R S : M5} (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A C T B Q P : Fin 6}
    (s : Sorted (fun i => σ * height (R 4) i) A C T B Q P) :
    ∃ I J k : Fin 6, Matched (K.a A) (K.a C) (K.a Q) I J k := by
  obtain ⟨H, d⟩ := exists_separated s
  have low (i j : Fin 6) : ‖vertex i - vertex j‖ ^ 2 -
      (σ * height (R 4) i - σ * height (R 4) j) ^ 2 ≤ ‖mean (K.a i) - mean (K.a j)‖ ^ 2 := by
    rw [sign_sq hσ]
    exact edge_le K hR hS i j
  have nAC : A ≠ C := fun e => by
    have h := s.AC
    rw [e] at h
    exact lt_irrefl _ h
  have oAQ : ¬ Same A Q := fun h => s.opp (h.trans s.sBQ.symm)
  have oAH : ¬ Same A H := fun h => oAQ (h.trans d.sQH.symm)
  have oCQ : ¬ Same C Q := fun h => oAQ (s.sAC.trans h)
  have oCH : ¬ Same C H := fun h => oAH (s.sAC.trans h)
  have eAC := low A C
  have eQH := low Q H
  have eAQ := low A Q
  have eAH := low A H
  have eCQ := low C Q
  have eCH := low C H
  rw [dist_same nAC s.sAC] at eAC
  rw [dist_same d.ne d.sQH] at eQH
  rw [dist_opposite oAQ] at eAQ
  rw [dist_opposite oAH] at eAH
  rw [dist_opposite oCQ] at eCQ
  rw [dist_opposite oCH] at eCH
  have dAC := d.AC
  have dQH := d.QH
  have dAQ := d.AQ
  have dCQ := d.CQ
  have dCH := d.CH
  have rA := K.row A
  have rC := K.row C
  have rQ := K.row Q
  have rH := K.row H
  obtain ⟨I, J, IJ, sIJ, eIJ, long⟩ := long_edge rA rC (by linarith)
  obtain ⟨k, l, kl, skl, ekl, -⟩ := long_edge rQ rH (by linarith)
  have mI := rA.le_one I
  have mJ := rC.le_one J
  have mk := rQ.le_one k
  have ml := rH.le_one l
  have xI : 1/2 < K.a A I := by linarith
  have yJ : 1/2 < K.a C J := by linarith
  have zk : 1/2 < K.a Q k := by linarith
  have wl : 1/2 < K.a H l := by linarith
  have Ik := ne_of_far rA rQ xI zk (by linarith)
  have Jk := ne_of_far rC rQ yJ zk (by linarith)
  have Jl := ne_of_far rC rH yJ wl (by linarith)
  have Il : I ≠ l := by
    rcases d.AH with h | ⟨h, g, g'⟩
    · exact ne_of_far rA rH xI wl (by linarith)
    · have m := miss_le eIJ eAC (dist_mean_le_misses rA rC IJ sIJ) g
      have m' := miss_le ekl eQH (dist_mean_le_misses rQ rH kl skl) g'
      exact ne_of_near rA rH (by linarith) (by linarith) (by linarith)
  have o := not_same_of_disjoint IJ kl sIJ skl Ik Il Jk Jl
  exact ⟨I, J, k, IJ, sIJ, o, xI, yJ, zk, long,
    dist_mean_opposite rC rQ (K.pos C) (fun h => o (sIJ.trans h)) yJ zk⟩

end Simplex5
