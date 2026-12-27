module

public import MinimalityExtra.ThreefoldShapeNear

/-!
# Symmetric solids near the SeptopertM18

A solid `w` near the SeptopertM18 is called symmetric if, after an isometry, every permutation of the three coordinates permutes its
vertices. The isometry may be far from the identity. Here such a solid is written as `w 6 + s • cap x z p`, with unit vectors `p` that have the
same product for any two of them (`shape`). `x`, `z`, `s`, `p` are continuous functions of `w` (`eventually_shape`).

Proof: The distances between the vertices of the SeptopertM18 tell the kinds of vertices apart. So a permutation of the coordinates permutes the
three neighbors of the apex, and the other three vertices in the same way. Different permutations of the coordinates give different permutations of
the neighbors, since the solid is not flat. So all six permutations of the neighbors occur, and the products of the edges at the apex do not
change under them.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace ThreefoldNear

open Robust ArcCap

/-- The SeptopertM18 with integer coordinates. -/
noncomputable def m18 : Fin 7 → ℝ³ :=
  ![!₂[-18, 9, 9], !₂[9, -18, 9], !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3], !₂[3, 3, 17], !₂[-9, -9, -9]]

/-- The squares of the distances between the vertices of the SeptopertM18. -/
def sqd : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1458, 1458, 1297, 541, 541, 729], ![1458, 0, 1458, 541, 1297, 541, 729], ![1458, 1458, 0, 541, 541, 1297, 729],
    ![1297, 541, 541, 0, 392, 392, 964], ![541, 1297, 541, 392, 0, 392, 964], ![541, 541, 1297, 392, 392, 0, 964],
    ![729, 729, 729, 964, 964, 964, 0]]

theorem sq_norm_m18 (i j : Fin 7) : ‖m18 i - m18 j‖ ^ 2 = sqd i j := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  fin_cases i <;> fin_cases j <;> simp [m18, sqd] <;> norm_num

theorem sqd_le (i j : Fin 7) : sqd i j ≤ 1458 := by revert i j; decide

theorem norm_m18_le (i j : Fin 7) : ‖m18 i - m18 j‖ < 39 := by
  have h1 := sq_norm_m18 i j
  have h2 : (sqd i j : ℝ) ≤ 1458 := by exact_mod_cast sqd_le i j
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h1]; linarith)

/-- Close to the SeptopertM18. -/
def Near (w : Fin 7 → ℝ³) : Prop := ∀ i, ‖w i - m18 i‖ < 1 / 1000

theorem Near.dist {w : Fin 7 → ℝ³} (h : Near w) (i j : Fin 7) : |‖w i - w j‖ - ‖m18 i - m18 j‖| < 1 / 500 := by
  have h1 := abs_norm_sub_norm_le (w i - w j) (m18 i - m18 j)
  have h2 : w i - w j - (m18 i - m18 j) = (w i - m18 i) - (w j - m18 j) := by abel
  rw [h2] at h1
  have h3 := norm_sub_le (w i - m18 i) (w j - m18 j)
  linarith [h i, h j]

/-- Distances that are almost the same come from equal distances in the SeptopertM18. -/
theorem sqd_eq {w w' : Fin 7 → ℝ³} (h : Near w) (h' : Near w') {i j k l : Fin 7} (e : |‖w i - w j‖ - ‖w' k - w' l‖| < 1 / 200) :
    sqd k l = sqd i j := by
  have a1 := abs_lt.1 (h.dist i j)
  have a2 := abs_lt.1 (h'.dist k l)
  have a3 := abs_lt.1 e
  have b1 := norm_m18_le i j
  have b2 := norm_m18_le k l
  have c1 := norm_nonneg (m18 i - m18 j)
  have c2 := norm_nonneg (m18 k - m18 l)
  have d1 := sq_norm_m18 i j
  have d2 := sq_norm_m18 k l
  generalize ‖m18 i - m18 j‖ = a at *
  generalize ‖m18 k - m18 l‖ = b at *
  have e1 : (sqd k l : ℝ) < sqd i j + 1 := by nlinarith only [a3, a1, b1, c1, d1, a2, b2, d2]
  have e2 : (sqd i j : ℝ) < sqd k l + 1 := by nlinarith only [a3, a1, b1, c1, d1, a2, c2, d2]
  norm_cast at e1 e2
  omega

theorem labels_up : ∀ a b c d : Fin 7, sqd b a = 729 → sqd c a = 729 → sqd d a = 729 → sqd b c = 1458 → sqd b d = 1458 →
    sqd c d = 1458 → a = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), b = up (ρ 0) ∧ c = up (ρ 1) ∧ d = up (ρ 2) := by decide +kernel

theorem labels_low : ∀ (e : Fin 7) (k : Fin 3), sqd e (up k) = 1297 → e = low k := by decide

/-- A map of the labels that keeps the distances of the SeptopertM18 is a permutation of the three edges at the apex. -/
theorem exists_label_perm {σ : Fin 7 → Fin 7} (h : ∀ i j, sqd (σ i) (σ j) = sqd i j) :
    σ 6 = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ k, σ (up k) = up (ρ k) ∧ σ (low k) = low (ρ k) := by
  obtain ⟨h6, ρ, h0, h1, h2⟩ := labels_up (σ 6) (σ 0) (σ 1) (σ 2) (h 0 6) (h 1 6) (h 2 6) (h 0 1) (h 0 2) (h 1 2)
  have hu : ∀ k, σ (up k) = up (ρ k) := by
    intro k; fin_cases k
    exacts [h0, h1, h2]
  refine ⟨h6, ρ, fun k => ⟨hu k, labels_low _ _ ?_⟩⟩
  rw [← hu, h]
  revert k; decide

theorem base_m18 : Base m18 sqd (64 / 81) (22 / 81) 0 27 edgesM18 where
  sq_norm := sq_norm_m18
  labels _ h := exists_label_perm h
  one_le := by norm_num
  g_ge := by norm_num
  g_le := le_rfl
  sym := sym_edgesM18
  eq i := by fin_cases i <;> ext j <;> fin_cases j <;> simp [m18, cap, capSolid, edgesM18] <;> norm_num

theorem eventually_near : ∀ᶠ w in 𝓝 m18, Near w := by
  refine eventually_all.2 fun i => ?_
  have : ContinuousAt (fun w : Fin 7 → ℝ³ => ‖w i - m18 i‖) m18 :=
    ((continuous_apply i).sub continuous_const).norm.continuousAt
  exact this.eventually (gt_mem_nhds (by simp))

/-- **Near the SeptopertM18, the symmetric solids are the solids `a + s • cap x z p`** with `x`, `z`, `p` close to those of the SeptopertM18. The product
`g` of two unit edges has the sign of the product of two edges of `w`. -/
theorem eventually_shape {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 m18, Symm w → ∃ (x z g s : ℝ) (p : Fin 3 → ℝ³),
    |x - 64 / 81| < ε ∧ |z - 22 / 81| < ε ∧ |g| < ε ∧ 0 < s ∧ Sym g p ∧ (∀ i, ‖p i - edgesM18 i‖ < ε) ∧
      (∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = w 6 + s • cap x z p i) ∧
      (g = ⟪w 0 - w 6, w 1 - w 6⟫ / s ^ 2) := by
  simpa only [sub_zero] using base_m18.eventually_shape hε

/-- Statements about all solids near the SeptopertM18, with a radius for each vertex. -/
theorem exists_radius_of_eventually {P : (Fin 7 → ℝ³) → Prop} (h : ∀ᶠ w in 𝓝 m18, P w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - m18 i‖ < ε) → P w := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun w hw => H ((dist_pi_lt_iff hε).2 fun i => by rw [dist_eq_norm]; exact hw i)⟩

end ThreefoldNear
