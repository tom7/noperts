module

public import Compact.Fivefold
public import Nopert231.Definition

@[expose] public section

/-!
# The solids near #231, and the checker

`verts s` has 20 vertices: the four seeds `s`, and their images when they are turned around the `z`-axis by multiples of 72 degrees. Here these are numbered, and compared with rational
points: if the seeds are within `10⁻¹³` of the table `seedVertex`, the coordinates of all vertices are within `1.42 · 10⁻¹³` of `approx`. The solid is a nopert, if its root boxes are covered.
-/

namespace CompactNopert231

open Compact hiding turn verts
open Nopert231 Real
open scoped Matrix

local notation "φ" => golden
local notation "τ" => tan36

/-! ### The rotation -/

theorem sqrt5_bounds : 2236067977499789696 / 10 ^ 18 ≤ √5 ∧ √5 ≤ 2236067977499789697 / 10 ^ 18 :=
  ⟨(Real.le_sqrt' (by norm_num)).mpr (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

theorem cos72 : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination h5 / 8

theorem sin72_pos : 0 < sin (2 * π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- The angle of `k + 1` turns, also for `k = 4`. -/
theorem angle_add_one (k : Fin 5) :
    cos (2 * π * (k + 1 : Fin 5) / 5) = cos (2 * π * k / 5 + 2 * π / 5) ∧ sin (2 * π * (k + 1 : Fin 5) / 5) = sin (2 * π * k / 5 + 2 * π / 5) := by
  by_cases hk : k = 4
  · subst hk
    have e : 2 * π * ((4 : Fin 5) : ℕ) / 5 + 2 * π / 5 = 2 * π := by norm_num; ring
    rw [e]
    simp
  · have e : (((k + 1 : Fin 5) : ℕ) : ℝ) = k + 1 := by
      have : ((k + 1 : Fin 5) : ℕ) = k + 1 := by revert k; decide
      rw [this]; push_cast; rfl
    rw [e, show 2 * π * ((k : ℝ) + 1) / 5 = 2 * π * k / 5 + 2 * π / 5 by ring]
    exact ⟨rfl, rfl⟩

/-- The checker's rotation by 72 degrees is one more turn. -/
theorem axisTurn_turn (k : Fin 5) (p : ℝ³) : axisTurn *ᵥ (turn k p).ofLp = (turn (k + 1) p).ofLp := by
  have hpos := axisTurn_pos
  have hτ := tan36_pos
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : φ = (1 + √5) / 2 := rfl
  have ec : (1 - τ ^ 2) / (1 + τ ^ 2) = cos (2 * π / 5) := by
    rw [cos72, div_eq_iff hpos.ne', tan36_sq, hφ]
    linear_combination h5 / 2
  have es : 2 * τ / (1 + τ ^ 2) = sin (2 * π / 5) := by
    refine (pow_left_inj₀ (by positivity) sin72_pos.le two_ne_zero).mp ?_
    rw [Real.sin_sq, ← ec]
    field_simp
    ring
  obtain ⟨hc, hs⟩ := angle_add_one k
  rw [axisTurn_mulVec]
  simp only [turn, hc, hs, Real.cos_add, Real.sin_add, ← ec, ← es]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The cosine and the sine of the angles. -/
def cosine : Fin 5 → ℚ := ![1, 309016994374947424 / 10 ^ 18, -809016994374947424 / 10 ^ 18, -809016994374947424 / 10 ^ 18, 309016994374947424 / 10 ^ 18]
def sine : Fin 5 → ℚ := ![0, 951056516295153572 / 10 ^ 18, 587785252292473129 / 10 ^ 18, -587785252292473129 / 10 ^ 18, -951056516295153572 / 10 ^ 18]

theorem cosine_sine_close (k : Fin 5) : |cos (2 * π * k / 5) - cosine k| ≤ 1 / 10 ^ 17 ∧ |sin (2 * π * k / 5) - sine k| ≤ 1 / 10 ^ 17 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have c1 : |cos (2 * π / 5) - 309016994374947424 / 10 ^ 18| ≤ 1 / 10 ^ 17 := by
    rw [cos72, abs_le]; constructor <;> linarith
  have c2' : cos (2 * (2 * π / 5)) = -(√5 + 1) / 4 := by rw [Real.cos_two_mul, cos72]; linear_combination h5 / 8
  have c2 : |cos (2 * (2 * π / 5)) - -809016994374947424 / 10 ^ 18| ≤ 1 / 10 ^ 17 := by
    rw [c2', abs_le]; constructor <;> linarith
  have root : ∀ {x a : ℝ}, 0 ≤ x → 1 / 10 ^ 17 ≤ a → (a - 1 / 10 ^ 17) ^ 2 ≤ x ^ 2 → x ^ 2 ≤ (a + 1 / 10 ^ 17) ^ 2 → |x - a| ≤ 1 / 10 ^ 17 := fun hx ha h h' => by
    rw [abs_le]
    constructor
    · linarith [(pow_le_pow_iff_left₀ (by linarith) hx two_ne_zero).mp h]
    · linarith [(pow_le_pow_iff_left₀ hx (by linarith) two_ne_zero).mp h']
  have q1 : sin (2 * π / 5) ^ 2 = (5 + √5) / 8 := by rw [Real.sin_sq, cos72]; linear_combination -h5 / 16
  have q2 : sin (2 * (2 * π / 5)) ^ 2 = (5 - √5) / 8 := by rw [Real.sin_sq, c2']; linear_combination -h5 / 16
  have s1 : |sin (2 * π / 5) - 951056516295153572 / 10 ^ 18| ≤ 1 / 10 ^ 17 := by
    refine root sin72_pos.le (by norm_num) ?_ ?_ <;> rw [q1] <;> linarith
  have s2 : |sin (2 * (2 * π / 5)) - 587785252292473129 / 10 ^ 18| ≤ 1 / 10 ^ 17 := by
    refine root (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le (by norm_num) ?_ ?_ <;> rw [q2] <;> linarith
  have neg : ∀ {x a : ℝ}, |x - a| ≤ 1 / 10 ^ 17 → |-x - -a| ≤ 1 / 10 ^ 17 := fun h => by rwa [neg_sub_neg, abs_sub_comm]
  fin_cases k
  · simp [cosine, sine]
  · simpa [cosine, sine] using And.intro c1 s1
  · rw [show 2 * π * (((⟨2, by decide⟩ : Fin 5) : ℕ) : ℝ) / 5 = 2 * (2 * π / 5) by push_cast; ring]
    simpa [cosine, sine] using And.intro c2 s2
  · rw [show 2 * π * (((⟨3, by decide⟩ : Fin 5) : ℕ) : ℝ) / 5 = 2 * π - 2 * (2 * π / 5) by push_cast; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    have := neg s2
    rw [← neg_div] at this
    simpa [cosine, sine] using And.intro c2 this
  · rw [show 2 * π * (((⟨4, by decide⟩ : Fin 5) : ℕ) : ℝ) / 5 = 2 * π - 2 * π / 5 by push_cast; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    have := neg s1
    rw [← neg_div] at this
    simpa [cosine, sine] using And.intro c1 this

/-! ### The vertices -/

/-- Image `k` of seed `j` is vertex `4 k + j`. -/
def index (k : Fin 5) (j : Fin 4) : Fin 20 := ⟨4 * k + j, by omega⟩

/-- The coordinates of the vertices of `verts s`. -/
noncomputable def coords (s : Fin 4 → ℝ³) (n : Fin 20) : Fin 3 → ℝ :=
  (turn ⟨n / 4, by omega⟩ (s ⟨n % 4, by omega⟩)).ofLp

theorem coords_index (s : Fin 4 → ℝ³) (k : Fin 5) (j : Fin 4) : coords s (index k j) = (turn k (s j)).ofLp := by
  have h1 : (⟨(index k j).val / 4, by omega⟩ : Fin 5) = k := Fin.ext (by simp only [index]; omega)
  have h2 : (⟨(index k j).val % 4, by omega⟩ : Fin 4) = j := Fin.ext (by simp only [index]; omega)
  rw [coords, h1, h2]

theorem exists_index (n : Fin 20) : ∃ k j, n = index k j := ⟨⟨n / 4, by omega⟩, ⟨n % 4, by omega⟩, Fin.ext (by simp only [index]; omega)⟩

theorem verts_coords (s : Fin 4 → ℝ³) : Compact.verts (coords s) = verts s := by
  ext p
  simp only [Compact.verts, verts, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, j, rfl⟩ := exists_index n
    exact ⟨k, j, by rw [coords_index]⟩
  · rintro ⟨k, j, rfl⟩
    exact ⟨index k j, by rw [coords_index]⟩

/-- The rotation by 72 degrees maps vertices to vertices. -/
theorem turn_coords (s : Fin 4 → ℝ³) (n : Fin 20) : ∃ n', axisTurn *ᵥ coords s n = coords s n' := by
  obtain ⟨k, j, rfl⟩ := exists_index n
  exact ⟨index (k + 1) j, by rw [coords_index, coords_index, axisTurn_turn]⟩

/-- Image `k` of seed `j` of the table, with the rational cosine and sine. -/
def approx (k : Fin 5) (j : Fin 4) : Fin 3 → ℚ :=
  ![cosine k * seedVertex j 0 - sine k * seedVertex j 1, sine k * seedVertex j 0 + cosine k * seedVertex j 1, seedVertex j 2]

theorem seedVertex_le_one : ∀ j i, |seedVertex j i| ≤ 1 := by decide +kernel

/-- If the seeds move by `10⁻¹³` in each coordinate, the other vertices move by at most `√2` times as much. -/
theorem coords_close {s : Fin 4 → ℝ³} (h : ∀ j i, |s j i - seedVertex j i| ≤ 1 / 10 ^ 13) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    |coords s (index k j) i - approx k j i| ≤ 142 / 10 ^ 15 := by
  obtain ⟨hc, hs⟩ := cosine_sine_close k
  have h1 : ∀ i, |(seedVertex j i : ℝ)| ≤ 1 := fun i => by exact_mod_cast seedVertex_le_one j i
  -- a rotation of a short vector, and the errors of the cosine and the sine
  have key : ∀ {a b a' b' u v x y : ℝ}, a ^ 2 + b ^ 2 = 1 → |a - a'| ≤ 1 / 10 ^ 17 → |b - b'| ≤ 1 / 10 ^ 17 → |u - x| ≤ 1 / 10 ^ 13 → |v - y| ≤ 1 / 10 ^ 13 →
      |x| ≤ 1 → |y| ≤ 1 → |a * u + b * v - (a' * x + b' * y)| ≤ 142 / 10 ^ 15 := by
    intro a b a' b' u v x y hab ha hb hu hv hx hy
    have e : a * u + b * v - (a' * x + b' * y) = a * (u - x) + b * (v - y) + ((a - a') * x + (b - b') * y) := by ring
    have h2 : |a * (u - x) + b * (v - y)| ≤ 1415 / 10 ^ 16 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      have hu2 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
      have hv2 := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
      have : (a * (u - x) + b * (v - y)) ^ 2 + (a * (v - y) - b * (u - x)) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 := by
        linear_combination ((u - x) ^ 2 + (v - y) ^ 2) * hab
      linarith [sq_nonneg (a * (v - y) - b * (u - x))]
    have h3 : |(a - a') * x| ≤ 1 / 10 ^ 17 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans ha
    have h4 : |(b - b') * y| ≤ 1 / 10 ^ 17 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hb
    rw [e]
    have := abs_add_le (a * (u - x) + b * (v - y)) ((a - a') * x + (b - b') * y)
    have := abs_add_le ((a - a') * x) ((b - b') * y)
    linarith
  have e := Real.cos_sq_add_sin_sq (2 * π * k / 5)
  rw [coords_index]
  fin_cases i
  · have := key (b := -sin (2 * π * k / 5)) (b' := -sine k) (by rw [neg_sq]; exact e) hc (by rwa [neg_sub_neg, abs_sub_comm]) (h j 0) (h j 1) (h1 0) (h1 1)
    simpa [turn, approx, sub_eq_add_neg] using this
  · have := key (by rw [add_comm]; exact e) hs hc (h j 0) (h j 1) (h1 0) (h1 1)
    simpa [turn, approx] using this
  · simpa [turn, approx] using (h j 2).trans (show (1 / 10 ^ 13 : ℝ) ≤ 142 / 10 ^ 15 by norm_num)

/-- **`verts s` is a nopert**, if its root boxes are covered in all view charts. -/
theorem isNopert_of_covered {s : Fin 4 → ℝ³} (h : ∀ j i, |s j i - seedVertex j i| ≤ 1 / 10 ^ 13)
    (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun n => coords s n ∘ shift i) (.c5 i) [] c root) : IsNopert (verts s) := by
  have hx := abs_le.mp (coords_close h 0 1 0)
  have h0 := abs_le.mp (coords_close h 0 0 2)
  have h3 := abs_le.mp (coords_close h 0 3 2)
  have ex : approx 0 1 0 < -1 / 10 := by decide +kernel
  have e0 : 1 / 2 < approx 0 0 2 := by decide +kernel
  have e3 : approx 0 3 2 < 0 := by decide +kernel
  have ex := (Rat.cast_lt (K := ℝ)).mpr ex
  have e0 := (Rat.cast_lt (K := ℝ)).mpr e0
  have e3 := (Rat.cast_lt (K := ℝ)).mpr e3
  push_cast at ex e0 e3
  rw [← verts_coords]
  refine isNopert_of_covered_c5 (turn_coords s) (j := index 0 1) (j₁ := index 0 0) (j₂ := index 0 3) (fun h => ?_) (fun h => ?_) H
  · rw [h] at hx; linarith [hx.1]
  · rw [h] at h0; linarith [h0.1, h3.2]

end CompactNopert231

end
