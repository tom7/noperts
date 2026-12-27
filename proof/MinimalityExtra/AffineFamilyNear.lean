module

public import MinimalityExtra.AffineFamily
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Affine images close to a member of the family

If an affine map moves the apex and its three neighbors by at most 0.04 (the edges at the apex have length 1), then the image satisfies the hypotheses of
`AffineFamily.symmetric_of_not_isRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.AffineFamily

theorem close_of_near {e₁ e₂ a b : ℝ³} {x z : ℝ} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h : ⟪e₁, e₂⟫ ≤ 0) (hx : x ≤ 81 / 100) (hz : z ≤ 31 / 100)
    (hxz : 1 < 2 * x + z) (ha : ‖a - e₁‖ ≤ 2 / 25) (hb : ‖b - e₂‖ ≤ 2 / 25) : Close x z a b := by
  have bd : ∀ {e a : ℝ³}, ‖e‖ = 1 → ‖a - e‖ ≤ 2 / 25 → 23 / 25 ≤ ‖a‖ ∧ ‖a‖ ≤ 27 / 25 := fun {e a} h h' => by
    have t1 := norm_le_norm_add_norm_sub' a e
    have t2 := norm_sub_norm_le e a
    rw [norm_sub_rev] at t2
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := bd h1 ha
  obtain ⟨b1, b2⟩ := bd h2 hb
  have s1 : 2 ≤ ‖e₁ - e₂‖ ^ 2 := by rw [norm_sub_sq_real, h1, h2]; linarith only [h]
  have s2 : 1414 / 1000 ≤ ‖e₁ - e₂‖ := by nlinarith only [hx, hz, hxz, s1, norm_nonneg (e₁ - e₂)]
  have s3 : ‖e₁ - e₂‖ ≤ ‖a - b‖ + ‖a - e₁‖ + ‖b - e₂‖ := by
    calc ‖e₁ - e₂‖ = ‖(a - b) - (a - e₁) + (b - e₂)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith only [norm_sub_le (a - b) (a - e₁)])
  have s4 : 1254 / 1000 ≤ ‖a - b‖ := by linarith only [ha, hb, s2, s3]
  have s5 : (1254 / 1000) ^ 2 ≤ ‖a - b‖ ^ 2 := by gcongr
  have s6 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 8 / 25 := by rw [abs_le]; constructor <;> nlinarith only [a1, b1, b2, a2]
  unfold Close
  calc (2 * x + z - 1) * |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (93 / 100) * (8 / 25) := by gcongr; linarith only [hx, hz]
    _ < (19 / 100) * (1254 / 1000) ^ 2 := by norm_num
    _ ≤ _ := by gcongr <;> linarith only [hx, hz, hxz]

theorem symmetric_of_affine_image (e : Fin 3 → ℝ³) (x z : ℝ) (f : ℝ³ ≃ᵃ[ℝ] ℝ³) (hli : LinearIndependent ℝ e) (h1 : ∀ i, ‖e i‖ = 1)
    (hg : ∀ i j, i ≠ j → ⟪e i, e j⟫ ≤ 0) (hz : 0 < z) (hz' : z ≤ 31 / 100) (hx' : x ≤ 81 / 100) (hxz : 1 < x + z)
    (h0 : dist (f 0) 0 ≤ 1 / 25) (hf : ∀ i, dist (f (e i)) (e i) ≤ 1 / 25) (hN : ¬ IsRupert ((solid (e 0) (e 1) (e 2) x z).image f)) :
    (dist (f (e 0)) (f 0) = dist (f (e 1)) (f 0) ∧ dist (f (e 1)) (f 0) = dist (f (e 2)) (f 0)) ∧
      dist (f (e 0)) (f (e 1)) = dist (f (e 1)) (f (e 2)) ∧ dist (f (e 1)) (f (e 2)) = dist (f (e 0)) (f (e 2)) := by
  have hfe : ∀ y, f y = f 0 + f.linear y := fun y => by
    have := f.map_vadd 0 y
    rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at this
    exact this
  have hp : ∀ i, f.linear (e i) = f (e i) - f 0 := fun i => by rw [hfe (e i)]; abel
  have hn : ∀ i, ‖f.linear (e i) - e i‖ ≤ 2 / 25 := fun i => by
    have t1 := hf i
    rw [dist_eq_norm] at t1 h0
    rw [sub_zero] at h0
    calc ‖f.linear (e i) - e i‖ = ‖(f (e i) - e i) - f 0‖ := by rw [hp]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hL : LinearIndependent ℝ ![f.linear (e 0), f.linear (e 1), f.linear (e 2)] := by
    have := hli.map' f.linear.toLinearMap f.linear.ker
    convert this using 1
    funext i; fin_cases i <;> rfl
  have hc : ∀ i j, i ≠ j → Close x z (f.linear (e i)) (f.linear (e j)) := fun i j hij =>
    close_of_near (h1 i) (h1 j) (hg i j hij) hx' hz' (by linarith) (hn i) (hn j)
  have := symmetric_of_not_isRupert hL hz (by linarith) hxz (hc 0 1 (by decide)) (hc 1 2 (by decide)) (hc 2 0 (by decide)) fun hR => hN ?_
  · obtain ⟨⟨n1, n2⟩, i1, i2⟩ := this
    have d1 : ∀ i j, dist (f (e i)) (f (e j)) = ‖f.linear (e i) - f.linear (e j)‖ := fun i j => by rw [dist_eq_norm, hp, hp]; congr 1; abel
    have d2 : ∀ i, dist (f (e i)) (f 0) = ‖f.linear (e i)‖ := fun i => by rw [dist_eq_norm, hp]
    rw [d1, d1, d1, d2, d2, d2]
    refine ⟨⟨n1, n2⟩, ?_, ?_⟩ <;> rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
    · rw [i1, n1, n2]
    · rw [i2, n1]
  · have e1 : (solid (e 0) (e 1) (e 2) x z).image f =
        (solid (f.linear (e 0)) (f.linear (e 1)) (f.linear (e 2)) x z).image fun y => f 0 + y := by
      simp only [solid, Finset.image_insert, Finset.image_singleton, add_zero]
      rw [hfe (e 0), hfe (e 1), hfe (e 2), hfe (z • e 0 + x • e 1 + x • e 2), hfe (x • e 0 + z • e 1 + x • e 2), hfe (x • e 0 + x • e 1 + z • e 2)]
      simp only [map_add, map_smul]
    rw [e1]
    exact Noperts.isRupert_image_add _ _ hR

/-- A box of lengths and angles in which the hypotheses hold. -/
theorem close_of_box {a b : ℝ³} {x z : ℝ} (hx : x ≤ 81 / 100) (hz : z ≤ 31 / 100) (hxz : 1 < 2 * x + z) (a1 : 91 / 100 ≤ ‖a‖ ^ 2) (a2 : ‖a‖ ^ 2 ≤ 109 / 100)
    (b1 : 91 / 100 ≤ ‖b‖ ^ 2) (b2 : ‖b‖ ^ 2 ≤ 109 / 100) (h : |⟪a, b⟫| ≤ 1 / 10) : Close x z a b := by
  have s5 : 162 / 100 ≤ ‖a - b‖ ^ 2 := by rw [norm_sub_sq_real]; linarith [le_abs_self ⟪a, b⟫]
  have s6 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 18 / 100 := by rw [abs_le]; constructor <;> linarith
  unfold Close
  calc (2 * x + z - 1) * |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (93 / 100) * (18 / 100) := by gcongr; linarith only [hx, hz]
    _ < (19 / 100) * (162 / 100) := by norm_num
    _ ≤ _ := by gcongr <;> linarith

/-- An example without symmetry, with the parameters of the Septopert: the lengths are `1`, `1`, `21 / 20`, at right angles. All hypotheses hold, and the solid is Rupert. -/
theorem example_affine : IsRupert (solid !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 21 / 20] (11 / 14) (2 / 7)) := by
  have n1 : ‖(!₂[1, 0, 0] : ℝ³)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have n2 : ‖(!₂[0, 1, 0] : ℝ³)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have n3 : ‖(!₂[0, 0, 21 / 20] : ℝ³)‖ ^ 2 = 441 / 400 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
  have i12 : ⟪(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0]⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three]
  have i23 : ⟪(!₂[0, 1, 0] : ℝ³), !₂[0, 0, 21 / 20]⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three]
  have i31 : ⟪(!₂[0, 0, 21 / 20] : ℝ³), !₂[1, 0, 0]⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hli : LinearIndependent ℝ ![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0], !₂[0, 0, 21 / 20]] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrArg (fun v : ℝ³ => v 0) hg
    have e1 := congrArg (fun v : ℝ³ => v 1) hg
    have e2 := congrArg (fun v : ℝ³ => v 2) hg
    simp [Fin.sum_univ_three] at e0 e1 e2
    intro i; fin_cases i <;> assumption
  by_contra hN
  have := symmetric_of_not_isRupert hli (by norm_num) (by norm_num) (by norm_num)
    (by unfold Close; rw [norm_sub_sq_real, n1, n2, i12]; norm_num)
    (by unfold Close; rw [norm_sub_sq_real, n2, n3, i23]; norm_num [abs_of_nonneg, abs_of_neg])
    (by unfold Close; rw [norm_sub_sq_real, n3, n1, i31]; norm_num [abs_of_nonneg, abs_of_neg]) hN
  have h := this.1.2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), n2, n3] at h
  norm_num at h

end MinimalityExtra.AffineFamily

end
