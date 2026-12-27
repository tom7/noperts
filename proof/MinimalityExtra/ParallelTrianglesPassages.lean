module

public import MinimalityExtra.ParallelTrianglesViews

/-!
# A finite passage of a solid with two parallel triangles and a tip

The solid is `ParallelTriangles.solid a b c h₀ h₁ h₂ m`, and the three products of `a`, `b`, `c` are equal to `-t`.

- `under_tri`: a point strictly inside a triangle of the screen.
- `isRupert_of_long_chord`: `ContactMirror.isRupert_of_chord` for the chord from `a` to `b` and the vertices `c` and `H - m c`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelTriangles

open ContactPassage ContactMirror AffineFamily

variable {a b c e w : ℝ³} {h₀ h₁ h₂ m t : ℝ} {V : Finset ℝ³}

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

/-! ## Points on the screen -/

/-- A point strictly inside a triangle of the screen. -/
theorem under_tri {k₀ k₁ k₂ y : ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (m0 : k₀ ∈ V) (m1 : k₁ ∈ V) (m2 : k₂ ∈ V) (hD : det3 (k₁ - k₀) (k₂ - k₀) w ≠ 0)
    {X Y r : ℝ} (hy : y = k₀ + X • (k₁ - k₀) + Y • (k₂ - k₀) + r • w) (hX : 0 < X) (hY : 0 < Y) (hXY : X + Y < 1) : Under V w y := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hD (z - k₀)
  refine under_of_combo (k := ![k₀, k₁, k₂]) (c := ![1 - X - Y, X, Y]) (a := ![1 - z0 - z1, z0, z1]) (r := -z2) (s := -r) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ m0, subset_convexHull ℝ _ m1, subset_convexHull ℝ _ m2]
  · intro i; fin_cases i
    exacts [show 0 < 1 - X - Y by linarith, hX, hY]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [sub_eq_iff_eq_add.1 hz']; module
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy]; module

/-! ## The chord from `a` to `b` -/

theorem linearIndependent_of_det3 {x y z : ℝ³} (h : det3 x y z ≠ 0) : LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h3 := congrArg (fun v : ℝ³ => v 0) hg
  have h4 := congrArg (fun v : ℝ³ => v 1) hg
  have h5 := congrArg (fun v : ℝ³ => v 2) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h3 h4 h5
  intro i
  refine (mul_eq_zero.1 (?_ : g i * det3 x y z = 0)).resolve_right h
  simp only [det3]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (y 1 * z 2 - y 2 * z 1) * h3 + (y 2 * z 0 - y 0 * z 2) * h4 + (y 0 * z 1 - y 1 * z 0) * h5
  · linear_combination (z 1 * x 2 - z 2 * x 1) * h3 + (z 2 * x 0 - z 0 * x 2) * h4 + (z 0 * x 1 - z 1 * x 0) * h5
  · linear_combination (x 1 * y 2 - x 2 * y 1) * h3 + (x 2 * y 0 - x 0 * y 2) * h4 + (x 0 * y 1 - x 1 * y 0) * h5

/-- **The chord from `a` to `b`** and the vertices `c` and `H - m c`. Let `U = (‖a‖² + ‖b‖² + 2 t) / 4` and `4 U d = ‖b‖² - ‖a‖²`. The number `L` is determined by the direction of the view. The hypothesis
`h₀ - h₁ < L < (h₀ - m) + (h₁ - m)` says that the three other vertices are strictly inside. -/
theorem isRupert_of_long_chord (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (hm : 1 / 2 ≤ m) (h2 : m < h₂) (h0' : h₀ < 1) (h10 : h₁ ≤ h₀) {U d L : ℝ}
    (hU : U = (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t) / 4) (hdU : 4 * (U * d) = ‖b‖ ^ 2 - ‖a‖ ^ 2) (hd : U * d ≠ 0)
    (hL : L * ((h₀ - h₁) * (‖c‖ ^ 2 + t + U * (1 - d ^ 2)) - (h₀ + h₁ + h₂ - m - 1) * d * (‖c‖ ^ 2 + t)) =
      (h₀ + h₁ + h₂ - m - 1) * ((h₀ - h₁) * (‖c‖ ^ 2 + t) - (h₀ + h₁ + h₂ - m - 1) * d * ‖c‖ ^ 2))
    (hL1 : h₀ - h₁ < L) (hL2 : L < h₀ + h₁ - 2 * m) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨R, hRd⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith only [hm, h2, h10, hL1, hL2, hRd]
  rw [← hRd] at hL
  obtain ⟨M, hM⟩ : ∃ M : ℝ³, M = (1 / 2 : ℝ) • (a + b) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ³, C = (1 / 2 : ℝ) • (a - b) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ³, p = c - M := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ³, s = R • c + (h₀ - h₁) • C := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ³, A = h₀ • a + h₁ • b + (h₂ - m) • c - M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = h₀ + h₁ - 1 - L := ⟨_, rfl⟩
  have hW : r • p + A = s - L • p := by rw [hA, hs, hp, hr, hC, hM, hRd]; module
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  have CC : ⟪C, C⟫ = U := by
    rw [hC, hU]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hab, ba]; simp only [real_inner_self_eq_norm_sq]; ring
  have Cc : ⟪C, c⟫ = 0 := by rw [hC]; simp only [inner_sub_left, real_inner_smul_left, hac, hbc]; ring
  have Cp : ⟪C, p⟫ = U * d := by
    rw [hp, inner_sub_right, Cc, hC, hM]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, ba,
      real_inner_self_eq_norm_sq]; linarith only [hdU]
  have pp : ⟪p, p⟫ = ‖c‖ ^ 2 + t + U := by
    rw [hp, hM, hU]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, ba, hac, hbc, ca, cb]; simp only [real_inner_self_eq_norm_sq]; ring
  have cp : ⟪c, p⟫ = ‖c‖ ^ 2 + t := by
    rw [hp, hM]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, ca, cb, real_inner_self_eq_norm_sq]; ring
  have Cs : ⟪C, s⟫ = (h₀ - h₁) * U := by rw [hs, inner_add_right, real_inner_smul_right, real_inner_smul_right, Cc, CC]; ring
  have sp : ⟪s, p⟫ = R * (‖c‖ ^ 2 + t) + (h₀ - h₁) * (U * d) := by rw [hs, inner_add_left, real_inner_smul_left, real_inner_smul_left, cp, Cp]
  have ss : ⟪s, s⟫ = R ^ 2 * ‖c‖ ^ 2 + (h₀ - h₁) ^ 2 * U := by
    nth_rewrite 1 [hs]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Cs, hs, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm C c, Cc, real_inner_self_eq_norm_sq]; ring
  obtain ⟨W, hWd⟩ : ∃ W : ℝ³, W = s - L • p := ⟨_, rfl⟩
  have Wp : ⟪W, p⟫ = ⟪s, p⟫ - L * ⟪p, p⟫ := by rw [hWd, inner_sub_left, real_inner_smul_left]
  have Ws : ⟪W, s⟫ = ⟪s, s⟫ - L * ⟪s, p⟫ := by rw [hWd, inner_sub_left, real_inner_smul_left, real_inner_comm s p]
  have key : U * d * ⟪W, s⟫ = (h₀ - h₁) * U * ⟪W, p⟫ := by
    rw [Wp, Ws, sp, ss, pp]; linear_combination U * hL
  have hW0 : W ≠ 0 := fun h => by
    have e1 : det3 W b c = (h₀ - h₁ + L) / 2 * det3 a b c := by rw [hWd, hs, hp, hC, hM]; coords
    rw [h, show det3 0 b c = 0 by simp [det3]] at e1
    exact mul_ne_zero (show (h₀ - h₁ + L) / 2 ≠ 0 by linarith only [h10, hL1]) hdet e1.symm
  have hWp : ⟪W, p⟫ ≠ 0 := fun h => by
    rw [h, mul_zero] at key
    have h' := (mul_eq_zero.1 key).resolve_left hd
    refine hW0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    nth_rewrite 2 [hWd]
    rw [inner_sub_right, real_inner_smul_right, h, h', mul_zero, sub_zero]
  have np : ⟪C - (U * d / ⟪W, p⟫) • W, p⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, Cp, div_mul_cancel₀ _ hWp, sub_self]
  have ns : ⟪C - (U * d / ⟪W, p⟫) • W, s⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, Cs, div_mul_eq_mul_div, key, mul_div_cancel_right₀ _ hWp, sub_self]
  have hAW : A = s - (L + r) • p := by linear_combination (norm := module) hW
  have hr0 : 0 < r := by linarith only [hm, hL2, hr]
  have hr1 : r < 1 := by linarith only [h0', h10, hL1, hr]
  have dA : det3 C p A = -(R / 2) * det3 a b c := by rw [hA, hp, hC, hM, hRd]; coords
  have hli : LinearIndependent ℝ ![C, p, A] :=
    linearIndependent_of_det3 (by rw [dA]; exact mul_ne_zero (by linarith only [hm, h2, h10, hL1, hL2, hRd]) hdet)
  have e1 : M + p = c := by rw [hp]; abel
  have e2 : M + A = h₀ • a + h₁ • b + (h₂ - m) • c := by rw [hA]; abel
  have e3 : M + C = a := by rw [hM, hC]; module
  have e4 : M - C = b := by rw [hM, hC]; module
  refine ContactMirror.isRupert_of_chord (M := M) hli hr0 (div_ne_zero hd hWp) (by rw [hW, ← hWd]; exact np) (by rw [hW, ← hWd, hAW, inner_sub_right, real_inner_smul_right, np, ns]; simp)
    (by rw [e1]; simp [solid]) (by rw [e2]; simp [solid]) (by rw [e3]; simp [solid]) (by rw [e4]; simp [solid]) fun y hy => ?_
  rw [e1, e2, e3, e4, hW]
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
  have am : |m| = m := abs_of_pos (by linarith only [hm, h0', h10, hL1, hL2])
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine .inr (.inr (.inr (.inr ⟨1 - L / R, -(1 / R), (h₀ - h₁) / R, ?_, ?_, ?_⟩)))
    · rw [hs, hp]; match_scalars <;> field_simp <;> ring
    · have k1 : L / R < 1 := by rw [div_lt_one hR0]; linarith only [hm, h2, hL2, hRd]
      have k2 : (h₀ - h₁) / R < 1 := by rw [div_lt_one hR0]; linarith only [hm, h2, hL1, hL2, hRd]
      rw [abs_of_nonneg (div_nonneg (by linarith only [h10]) hR0.le)]
      linarith only [k1, mul_pos hr0 (sub_pos.2 k2)]
    · rw [abs_of_nonneg (div_nonneg (by linarith only [h10]) hR0.le)]
      have := div_lt_div_of_pos_right hL1 hR0
      linarith only [this]
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inl rfl
  · refine .inr (.inr (.inr (.inr ⟨m - r, 1, -m, ?_, ?_, ?_⟩)))
    · rw [← hW, hA, hp, hC, hM]; module
    · rw [abs_neg, am]; linarith [mul_pos (show 0 < m by linarith only [hm, h0', h10, hL1, hL2]) (sub_pos.2 hr1)]
    · rw [abs_neg, am]; linarith only [hL2, hr]
  · refine .inr (.inr (.inr (.inr ⟨m - r, 1, m, ?_, ?_, ?_⟩)))
    · rw [← hW, hA, hp, hC, hM]; module
    · rw [am]; linarith [mul_pos (show 0 < m by linarith only [hm, h0', h10, hL1, hL2]) (sub_pos.2 hr1)]
    · rw [am]; linarith only [hL2, hr]
  · exact .inr (.inl rfl)

end MinimalityExtra.ParallelTriangles

end
