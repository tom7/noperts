module

public import Compact.Symmetric
public import Compact.Region

@[expose] public section

/-!
# The reduction for solids without symmetries

A cyclic shift of the coordinates and a factor bring each view into the form `(1, p, q)`, with `p` and `q` in `[-1, 1]`. So there are three view charts, and in each of them the
checker sees the solid with shifted coordinates (`Solid.chart`). The relative rotation is conjugated with the shift; this only shifts its quaternion.
-/

namespace Compact

open scoped Matrix

/-- The shift by `i` places. -/
def shift (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight i

theorem vec_shift (v : Pt) (i : Fin 3) : vec v ∘ shift i = vec (Compact.cyc^[i] v) := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

theorem Solid.chart_pts (P : Solid) (i : Fin 3) : (P.chart i).pts = P.pts.map Compact.cyc^[i] := by
  fin_cases i <;> simp [Solid.chart, Solid.cyc]

/-- Permute the coordinates of everything. -/
theorem InsideM.perm {J : Type*} {V : J → Fin 3 → ℝ} {r : ℝ → ℝ → Prop} {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r V n R) (σ : Equiv.Perm (Fin 3)) :
    InsideM r (fun j => V j ∘ σ) (n ∘ σ) (R.submatrix σ σ) := by
  obtain ⟨τ, h⟩ := h
  have hdot : ∀ d x : Fin 3 → ℝ, d ⬝ᵥ (x ∘ σ) = (d ∘ σ.symm) ⬝ᵥ x := by
    intro d x
    simp only [dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  refine ⟨τ ∘ σ, fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := h (d ∘ σ.symm) (by rw [← hdot, hd]) (fun h0 => hd0 (by
    funext k; simpa using congrFun h0 (σ k))) i
  refine ⟨j, ?_⟩
  have e : R.submatrix σ σ *ᵥ (V i ∘ σ) = (R *ᵥ V i) ∘ σ := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv σ _ _ (by simp)
  rw [e, hdot, hdot, hdot]
  exact hj

theorem submatrix_mem {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    R.submatrix σ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hR ⊢
  refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self]; exact hR.2⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hR.1, Matrix.submatrix_one_equiv]

/-- The view chart `i`. -/
theorem InsideM.chart {r : ℝ → ℝ → Prop} {P : Solid} {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InsideM r P.vert n R) (i : Fin 3) :
    InsideM r (P.chart i).vert (n ∘ shift i) (R.submatrix (shift i) (shift i)) := by
  refine (h.perm (shift i)).congr (fun j' => ?_) (fun j => ?_)
  · have hj : (P.chart i).pts[j'] ∈ P.pts.map Compact.cyc^[i] := P.chart_pts i ▸ List.getElem_mem _
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hj
    obtain ⟨j, hj⟩ := P.mem_vert hv
    exact ⟨j, by rw [hj, vec_shift, e]; rfl⟩
  · obtain ⟨j', hj'⟩ := (P.chart i).mem_vert (v := Compact.cyc^[i] P.pts[j]) (by rw [P.chart_pts]; exact List.mem_map_of_mem (List.getElem_mem _))
    exact ⟨j', by rw [hj', ← vec_shift]; rfl⟩

/-- Each view has the form `(1, p, q)` in one of the three charts, up to a factor. -/
theorem exists_view_chart (n : Fin 3 → ℝ) (hn : n ≠ 0) : ∃ (i : Fin 3) (c p q : ℝ), c ≠ 0 ∧ |p| ≤ 1 ∧ |q| ≤ 1 ∧ c • (n ∘ shift i) = ![1, p, q] := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |n i|
  have h0 : n i ≠ 0 := fun h => hn (funext fun k => abs_eq_zero.mp (le_antisymm (by simpa [h] using hi k) (abs_nonneg _)))
  have hb : ∀ k, |(n i)⁻¹ * n k| ≤ 1 := fun k => by
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_one]; exact hi k
  refine ⟨i, (n i)⁻¹, _, _, inv_ne_zero h0, hb (1 + i), hb (2 + i), ?_⟩
  funext k
  fin_cases k <;> simp [shift, h0]

theorem turnMat_shift (q₀ : ℝ) (w : Fin 3 → ℝ) (i : Fin 3) : turnMat q₀ (w ∘ shift i) = (turnMat q₀ w).submatrix (shift i) (shift i) := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [turnMat, shift] <;> ring

theorem qsq_shift (q₀ : ℝ) (w : Fin 3 → ℝ) (i : Fin 3) : qsq q₀ (w ∘ shift i) = qsq q₀ w := by
  fin_cases i <;> simp [qsq, shift, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Each pose is a pose in one of the three view charts.** -/
theorem exists_pose_chart {r : ℝ → ℝ → Prop} (hr : Homogeneous r) {P : Solid} {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r P.vert n R) :
    ∃ (i : Fin 3) (p q : ℝ), |p| ≤ 1 ∧ |q| ≤ 1 ∧ ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      Inside r (P.chart i).vert ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • R.submatrix (shift i) (shift i) = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  obtain ⟨i, l, p, q, hl, hp, hq, hv⟩ := exists_view_chart n hn
  have h1 := (h.chart i).smul hl
  rw [hv] at h1
  obtain ⟨q₀, u, hpos, hQ⟩ := exists_quaternion _ (submatrix_mem hR (shift i))
  obtain ⟨c, hc4, x, y, z, hx, hy, hz, _, hpos, hQ⟩ := (inChart_four hpos).pose hpos hQ
  exact ⟨i, p, q, hp, hq, c, hc4, x, y, z, hx, hy, hz, hpos, h1.inside hr hpos hQ, hQ⟩

end Compact

end
