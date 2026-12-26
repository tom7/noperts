module

public import MathlibSubset
public import MinimalityExtra.FamilyCubeMarginSound

/-!
# The terms of higher order

`K` is a solid of a box and `K₀` the solid in the center.  For a displacement of length `r`, `N` times the angular velocity is `Ω`, and `Ω₀` is its value in the
center; `T` and `T₀` are the same for the velocity.  This file has the two estimates behind the test of a rule: the velocity of a vertex in the picture
(`speed_le`), and the inequality for the corner at a side (`gain_of`).
-/

@[expose] public section

namespace NearSept.Within
open Minimality NearSept.Cube NearSept.Bound SymOpen
open scoped RealInnerProductSpace

/-- The length of a displacement. -/
noncomputable def ln (x : Fin 6 → ℝ) : ℝ := √(∑ q, x q ^ 2)

theorem ln_nonneg (x : Fin 6 → ℝ) : 0 ≤ ln x := Real.sqrt_nonneg _

theorem ln_sq (x : Fin 6 → ℝ) : ln x ^ 2 = ∑ q, x q ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem ln_le_sum (x : Fin 6 → ℝ) : ln x ≤ ∑ q, |x q| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [ln_sq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun q => |x q|) fun _ _ => abs_nonneg _

/-- A combination of six vectors. -/
theorem norm_comb_le (x : Fin 6 → ℝ) {v : Fin 6 → ℝ³} {B : ℝ} (hB : 0 ≤ B) (h : ∑ q, ‖v q‖ ^ 2 ≤ B ^ 2) : ‖∑ q, x q • v q‖ ≤ B * ln x := by
  have h1 : ‖∑ q, x q • v q‖ ≤ ∑ q, |x q| * ‖v q‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => by rw [norm_smul, Real.norm_eq_abs])
  refine h1.trans (le_of_sq_le_sq ?_ (mul_nonneg hB (ln_nonneg x)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => |x q|) fun q => ‖v q‖
  simp only [sq_abs] at h2
  rw [mul_pow, ln_sq, mul_comm (B ^ 2)]
  exact h2.trans (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section
variable {w D K K₀ Ω Ω₀ T T₀ : ℝ³} {o₀ o' u' v r : ℝ}

/-- The velocity of a vertex in the picture. -/
theorem speed_le (hw : ‖w‖ ≤ 10050) (hK : ‖K‖ ≤ 140000000) (hK₀ : ‖K - K₀‖ ≤ 2300000) (h₀ : ‖Ω₀‖ ≤ o₀ * r) (h' : ‖Ω - Ω₀‖ ≤ o' * r)
    (hT : ‖T - T₀‖ ≤ u' * r) (h : ‖cross w (D + cross Ω₀ K₀ + T₀)‖ ≤ v * r) :
    ‖cross w (D + cross Ω K + T)‖ ≤ (v + (o' * 140000000 + o₀ * 2300000 + u') * 10050) * r := by
  have e : cross w (D + cross Ω K + T) = cross w (D + cross Ω₀ K₀ + T₀) + cross w (cross (Ω - Ω₀) K + cross Ω₀ (K - K₀) + (T - T₀)) := by
    rw [← cross_add_right]; congr 1
    ext k; fin_cases k <;> simp [cross] <;> ring
  have h1 := (norm_cross_le (Ω - Ω₀) K).trans (mul_le_mul h' hK (norm_nonneg _) ((norm_nonneg _).trans h'))
  have h2 := (norm_cross_le Ω₀ (K - K₀)).trans (mul_le_mul h₀ hK₀ (norm_nonneg _) ((norm_nonneg _).trans h₀))
  have h3 := (norm_add_le (cross (Ω - Ω₀) K + cross Ω₀ (K - K₀)) (T - T₀)).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hT)
  have h4 := (norm_cross_le w _).trans (mul_le_mul hw h3 (norm_nonneg _) (by norm_num))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h h4).trans_eq ?_)
  ring
end

/-- The velocity `V` of a corner to the inside of the side `f`: it is enough that `N V` is greater than `κ` times the size `l` of the displacement. -/
theorem gain_of {w f V W : ℝ³} {N s κ o S r l : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (ho : 0 ≤ o) (hS : 0 ≤ S) (hl : 0 < l) (hr : r ≤ l) (hW : N * ‖W‖ ≤ o * r)
    (hV : N * ‖cross w V‖ ≤ S * r) (hκ : o * 803 * (‖cross w f‖ + s * ‖w‖) + s * S < κ) (h : κ * l ≤ N * det3 f V w) : Gain w 803 s ‖W‖ f V := by
  have hA : 0 ≤ ‖cross w f‖ + s * ‖w‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_right (hW.trans (mul_le_mul_of_nonneg_left hr ho)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 803) hA)
  have h2 := mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hr hS)) hs
  have h3 := mul_lt_mul_of_pos_right hκ hl
  refine lt_of_mul_lt_mul_left (a := N) ?_ hN.le
  linarith

end NearSept.Within
