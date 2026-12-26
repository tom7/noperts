module

public import SeptopertFamily.Basic
public import SeptopertFamily.Geometry

@[expose] public section

/-!
# Members of the family that are not noperts, and similar members

`vtx x` are the integer coordinates of the 7 points. Two operations give similar members: `x ↦ m + g x` for all parameters (`not_isNopert_affine`), and the
exchange of the two triangles (`familyVerts_swap`).

If one of the 7 points lies in the hull of the others, then the solid has at most 6 vertices, and it is Rupert. The last part has the cases of this kind that
`Sound.lean` needs. The heights of the triangles are given by `C = x₀ + 2 x₁ - 3 x₄` and `D = x₂ + 2 x₃ - 3 x₄`: three times the height over the apex
`(x₄, x₄, x₄)`, measured along `(1, 1, 1)`.
-/

namespace SeptopertFamily

/-- The integer coordinates of the 7 points (`familyVerts_eq`). -/
def vtx (x : Fin 5 → ℤ) : Fin 7 → Fin 3 → ℤ :=
  ![![x 0, x 1, x 1], ![x 1, x 0, x 1], ![x 1, x 1, x 0], ![x 2, x 3, x 3], ![x 3, x 2, x 3], ![x 3, x 3, x 2], ![x 4, x 4, x 4]]

/-- An integer point as a real one. -/
noncomputable def toR3 (v : Fin 3 → ℤ) : ℝ³ := WithLp.toLp 2 fun j => (v j : ℝ)

@[simp] theorem toR3_apply (v : Fin 3 → ℤ) (j : Fin 3) : toR3 v j = v j := rfl

theorem familyVerts_eq (x : Fin 5 → ℤ) : familyVerts x = Finset.univ.image fun k => toR3 (vtx x k) := by
  have e : ∀ a b c : ℤ, (!₂[(a : ℝ), b, c] : ℝ³) = toR3 ![a, b, c] := by
    intro a b c; ext j; fin_cases j <;> simp
  ext v
  simp only [familyVerts, e, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero, vtx,
    Matrix.cons_val_zero, Matrix.cons_val_succ, or_false, eq_comm]

/-! ### Similar members -/

/-- The parameters `m + g x` give the image of the points under `v ↦ m (1,1,1) + g v`. -/
theorem familyVerts_affine (x : Fin 5 → ℤ) (m g : ℤ) :
    familyVerts (fun i => m + g * x i) = (familyVerts x).image fun v => (!₂[(m : ℝ), m, m] : ℝ³) + (g : ℝ) • v := by
  rw [familyVerts_eq, familyVerts_eq, Finset.image_image]
  congr 1
  funext k
  ext j
  fin_cases k <;> fin_cases j <;> simp [vtx]

theorem not_isNopert_affine {x : Fin 5 → ℤ} (h : ¬ IsNopert (familyVerts x)) (m g : ℤ) (hg : g ≠ 0) :
    ¬ IsNopert (familyVerts fun i => m + g * x i) := by
  intro hN
  rw [familyVerts_affine] at hN
  exact h (isNopert_of_isNopert_image _ _ _ (by exact_mod_cast hg) hN)

/-- The two triangles can be exchanged. -/
theorem familyVerts_swap (x : Fin 5 → ℤ) : familyVerts ![x 2, x 3, x 0, x 1, x 4] = familyVerts x := by
  ext v
  simp [familyVerts]
  tauto

/-! ### A point in the hull of the others -/

/-- Point `i` is a combination of the others with the weights `w`. -/
theorem not_isNopert_of_weights {x : Fin 5 → ℤ} (i : Fin 7) (w : Fin 7 → ℤ) (h0 : ∀ k, 0 ≤ w k) (hi : w i = 0) (hD : 0 < ∑ k, w k)
    (h : ∀ c, ∑ k, w k * vtx x k c = (∑ k, w k) * vtx x i c) : ¬ IsNopert (familyVerts x) := by
  rw [familyVerts_eq]
  apply not_isNopert_of_mem_convexHull_erase _ i
  set D := ∑ k, w k
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hi' : (w i : ℝ) / D = 0 := by simp [hi]
  have := (convex_convexHull ℝ ((((Finset.univ.erase i).image fun k => toR3 (vtx x k)) : Finset ℝ³) : Set ℝ³)).sum_mem (t := Finset.univ.erase i)
    (w := fun k => (w k : ℝ) / D) (z := fun k => toR3 (vtx x k)) (fun k _ => div_nonneg (by exact_mod_cast h0 k) hDR.le)
    (by
      rw [Finset.sum_erase (f := fun k => (w k : ℝ) / D) _ hi', ← Finset.sum_div, div_eq_one_iff_eq hDR.ne']
      simp [D])
    (fun k hk => subset_convexHull ℝ _ (by rw [Finset.mem_coe]; exact Finset.mem_image_of_mem _ hk))
  convert this using 1
  rw [Finset.sum_erase _ (by rw [hi', zero_smul])]
  ext c
  have hc : ∑ k, (w k : ℝ) * (vtx x k c : ℝ) = (D : ℝ) * (vtx x i c : ℝ) := by exact_mod_cast h c
  simp only [toR3_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, hc]
  field_simp

/-- The first triangle is a point. -/
theorem not_isNopert_of_eq {x : Fin 5 → ℤ} (h : x 0 = x 1) : ¬ IsNopert (familyVerts x) :=
  not_isNopert_of_weights 0 ![0, 1, 0, 0, 0, 0, 0] (by decide) rfl (by decide) fun c => by
    fin_cases c <;> simp [Fin.sum_univ_succ, vtx, h]

/-- The apex lies between the triangles, or in the plane of one of them. -/
theorem not_isNopert_of_apex {x : Fin 5 → ℤ} (h1 : x 0 + 2 * x 1 - 3 * x 4 ≤ 0) (h2 : 0 ≤ x 2 + 2 * x 3 - 3 * x 4) : ¬ IsNopert (familyVerts x) := by
  by_cases h0 : x 0 + 2 * x 1 - 3 * x 4 = 0
  · refine not_isNopert_of_weights 6 ![1, 1, 1, 0, 0, 0, 0] (by decide) rfl (by decide) fun c => ?_
    fin_cases c <;> simp [Fin.sum_univ_succ, vtx] <;> linarith
  · obtain ⟨C, hC⟩ : ∃ C, C = -(x 0 + 2 * x 1 - 3 * x 4) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = x 2 + 2 * x 3 - 3 * x 4 := ⟨_, rfl⟩
    have hC0 : 0 < C := by omega
    have hD0 : 0 ≤ D := by omega
    refine not_isNopert_of_weights 6 ![D, D, D, C, C, C, 0] (fun k => by fin_cases k <;> simp <;> omega) rfl
      (by simp [Fin.sum_univ_succ]; omega) fun c => ?_
    fin_cases c <;> simp [Fin.sum_univ_succ, vtx] <;> subst hC hD <;> ring

/-- A vertex of the first triangle lies in the hull of the second triangle and the apex. The sign `s` is that of `x₂ - x₃`. -/
theorem not_isNopert_of_vertex {x : Fin 5 → ℤ} (s : ℤ) {C D : ℤ} (hC : C = x 0 + 2 * x 1 - 3 * x 4) (hD : D = x 2 + 2 * x 3 - 3 * x 4)
    (h : 0 < D) (hCD : C ≤ D) (hs : 0 < s * (x 2 - x 3)) (h1 : 0 ≤ s * (C * (x 2 - x 3) + 2 * D * (x 0 - x 1)))
    (h2 : 0 ≤ s * (C * (x 2 - x 3) - D * (x 0 - x 1))) : ¬ IsNopert (familyVerts x) := by
  have h3 : 0 ≤ s * (x 2 - x 3) * (D - C) := mul_nonneg hs.le (by linarith)
  have h4 : 0 < s * (x 2 - x 3) * D := mul_pos hs h
  refine not_isNopert_of_weights 0 ![0, 0, 0, s * (C * (x 2 - x 3) + 2 * D * (x 0 - x 1)), s * (C * (x 2 - x 3) - D * (x 0 - x 1)),
    s * (C * (x 2 - x 3) - D * (x 0 - x 1)), 3 * (s * (x 2 - x 3) * (D - C))] (fun k => by fin_cases k <;> simp <;> linarith) rfl
    (by simp [Fin.sum_univ_succ]; linarith) fun c => ?_
  fin_cases c <;> simp [Fin.sum_univ_succ, vtx] <;> subst hC hD <;> ring

end SeptopertFamily

end
