module

public import Compact.Reduction
public import Compact.Shift

@[expose] public section

/-!
# The reduction with three view charts

A cyclic shift of the coordinates and a factor bring each view into the form `(1, p, q)`, with `p` and `q` in `[-1, 1]`. So there are three view charts, and in each of them the
checker sees the solid with shifted coordinates (`Shift.lean`). The relative rotation is conjugated with the shift; this only shifts its quaternion.

This is for solids without symmetries, and for groups whose domain isn't in one of the charts. `Symmetry.ReducesCharts` has what depends on the group, like `Symmetry.Reduces` for one
chart. `none_reduces` is for the group that has only the identity.
-/

namespace Compact

open scoped Matrix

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

/-! ### The reduction -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {S : ℕ → Symmetry}

/-- The parts of the reduction that depend on the group, for three view charts. -/
structure Symmetry.ReducesCharts (S : ℕ → Symmetry) (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  group : IsFiniteGroup G
  /-- Each view has the form `(1, p, q)` in the domain of a view chart, up to a symmetry and a factor of any sign. -/
  view : ∀ n : Fin 3 → ℝ, n ≠ 0 → ∃ g ∈ G, ∃ (i : Fin 3) (c p q : ℝ), c ≠ 0 ∧ (S i).View p q ∧ c • ((g *ᵥ n) ∘ shift i) = ![1, p, q]
  /-- The views of a chart are in its root box. -/
  low : ∀ (i : Fin 3) (p q : ℝ), (S i).View p q → |p| ≤ 1 ∧ |q| ≤ 1
  /-- The rotation with the largest trace in its orbit is in the cell of each view chart. -/
  cell : ∀ {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}, 0 < n ⬝ᵥ n → IsMax G n R → ∀ {q₀ : ℝ} {u : Fin 3 → ℝ}, 0 < qsq q₀ u → qsq q₀ u • R = turnMat q₀ u →
    ∀ i : Fin 3, Cell (S i).rad (S i).walls (n ∘ shift i) q₀ (u ∘ shift i)

/-- **Each pose is equivalent to one in the domain of a view chart.** The relative rotation there is `act (g n) (g R gᵀ) h`, with shifted coordinates, for two symmetries `g` and `h`. -/
theorem exists_pose_charts {r : ℝ → ℝ → Prop} (hS : Symmetry.ReducesCharts S G) (hV : Acts G V) (hr : Homogeneous r) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r V n R) :
    ∃ g ∈ G, ∃ h ∈ G, ∃ (i : Fin 3) (p q : ℝ), (S i).View p q ∧ ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
      Cell (S i).rad (S i).walls ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧ Inside r (fun j => V j ∘ shift i) ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧
      0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • (act (g *ᵥ n) (g * R * gᵀ) h).submatrix (shift i) (shift i) = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  have hG := hS.group
  -- the view is in the domain of a chart
  obtain ⟨g, hg, i, l, p, q, hl, hd, hv⟩ := hS.view n hn
  have hn2 : 0 < (g *ᵥ n) ⬝ᵥ (g *ᵥ n) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    rw [dotProduct_self_eq_zero.mp h0.symm] at hv
    simpa using congrFun hv 0
  -- the rotation is in the cell
  obtain ⟨k, hk, hmax⟩ := exists_act_max hG hn2.ne' (g * R * gᵀ)
  have hR := act_mem hG hn2.ne' (conj_mem (hG.orth g hg) hR) hk
  obtain ⟨q₀, u, hpos, hQ⟩ := exists_quaternion _ hR
  have hcell := hS.cell hn2 hmax hpos hQ i
  -- the same with shifted coordinates
  have h1 := (((h.move hG hV hg).act hV hk).perm (shift i)).smul hl
  rw [hv] at h1
  rw [← qsq_shift q₀ u i] at hpos hQ
  have hQ : qsq q₀ (u ∘ shift i) • (act (g *ᵥ n) (g * R * gᵀ) k).submatrix (shift i) (shift i) = turnMat q₀ (u ∘ shift i) := by
    rw [turnMat_shift, ← hQ, Matrix.submatrix_smul]; rfl
  obtain ⟨c, hc, x, y, z, hx, hy, hz, ⟨m, e1, e2⟩, hpos, hQ⟩ := (inChart_four hpos).pose hpos hQ
  have hcell := hcell.scale l m
  rw [hv, e1, e2] at hcell
  exact ⟨g, hg, k, hk, i, p, q, hd, c, hc, x, y, z, hx, hy, hz, hcell, h1.inside hr hpos hQ, hpos, hQ⟩

end

/-! ### Without symmetries -/

/-- Each solid has the identity as a symmetry. -/
theorem acts_one {J : Type*} (V : J → Fin 3 → ℝ) : Acts {1} V := by
  rintro g rfl i
  exact ⟨i, Matrix.one_mulVec _⟩

/-- **The reduction for solids without symmetries.** -/
theorem none_reduces : Symmetry.ReducesCharts (fun _ => .none) {1} where
  group := ⟨Set.finite_singleton 1, rfl, by simp, by simp, by simp⟩
  view n hn := by
    obtain ⟨i, c, p, q, hc, hp, hq, e⟩ := exists_view_chart n hn
    have low : ((Symmetry.none.low : ℤ) : ℝ) = -1 := by simp [Symmetry.none]
    exact ⟨1, rfl, i, c, p, q, hc, ⟨low ▸ (abs_le.mp hp).1, low ▸ (abs_le.mp hq).1, (abs_le.mp hp).2, (abs_le.mp hq).2, fun h => absurd h (by decide),
      fun _ h => absurd h List.not_mem_nil⟩, by rwa [Matrix.one_mulVec]⟩
  low _ p q h := by
    have low : ((Symmetry.none.low : ℤ) : ℝ) = -1 := by simp [Symmetry.none]
    exact ⟨abs_le.mpr ⟨low ▸ h.low_p, h.p_le⟩, abs_le.mpr ⟨low ▸ h.low_q, h.q_le⟩⟩
  cell _ _ _ _ _ _ _ := fun _ h => absurd h List.not_mem_nil

end Compact

end
