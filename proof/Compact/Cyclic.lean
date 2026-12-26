module

public import Compact.Symmetric
public import Compact.Sound

@[expose] public section

/-!
# The reduction for solids without symmetries

A cyclic shift of the coordinates and a factor bring each view into the form `(1, p, q)`, with `p` and `q` in `[-1, 1]`. So there are three view charts, and in each of them the
checker sees the solid with shifted coordinates (`Solid.chart`, `covered_chart`). The relative rotation is conjugated with the shift; this only shifts its quaternion.
-/

namespace Compact

open scoped Matrix

/-- The shift by `i` places. -/
def shift (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight i

theorem vec_shift (v : Pt) (i : Fin 3) : vec v ∘ shift i = vec (Compact.cyc^[i] v) := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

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

/-! ### The solid with shifted coordinates -/

theorem Solid.chart_lists (P : Solid) (i : ℕ) : (P.chart i).lists = P.lists.map (List.map Compact.cyc^[i]) := by
  induction i with
  | zero => simp [Solid.chart]
  | succ i ih =>
    change (P.chart i).lists.map (List.map Compact.cyc) = _
    rw [ih, List.map_map]
    rw [Function.iterate_succ']
    exact List.map_congr_left fun l _ => List.map_map

theorem Solid.chart_pts (P : Solid) (i : ℕ) : (P.chart i).pts = P.pts.map Compact.cyc^[i] := (List.cons.inj (P.chart_lists i)).1

theorem Solid.chart_length (P : Solid) (i : ℕ) : (P.chart i).pts.length = P.pts.length := by rw [P.chart_pts, List.length_map]

theorem pick_map (i : ℕ) : ∀ (l : List Pt) (j : ℕ), pick (l.map Compact.cyc^[i]) j = Compact.cyc^[i] (pick l j)
  | [], _ => (Function.iterate_fixed rfl i).symm
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: w :: l, j + 1 => pick_map i (w :: l) j

/-- If a solid is between the lists of `P`, it is the same with shifted coordinates. -/
theorem Solid.Between.chart {P : Solid} {V : Fin P.pts.length → Fin 3 → ℝ} (h : P.Between V) (i : Fin 3) :
    (P.chart i).Between fun j => V (j.cast (P.chart_length i)) ∘ shift i := by
  obtain ⟨w, h0, h1, h⟩ := h
  have hl : (P.chart i).lists.length = P.lists.length := by rw [P.chart_lists, List.length_map]
  refine ⟨fun k => w (k.cast hl), fun k => h0 _, h1.trans_eq (Equiv.sum_comp (finCongr hl) w).symm, fun j => ?_⟩
  dsimp only
  rw [h, ← Equiv.sum_comp (finCongr hl)]
  funext a
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, finCongr_apply, Fin.val_cast]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (P.chart i).lists[k] = P.lists[k.cast hl].map Compact.cyc^[i] := by simp [P.chart_lists]
  rw [e, pick_map, ← vec_shift]
  rfl

/-- The result of the checker in a view chart, for the solid with the vertices `V`. -/
theorem covered_chart {P : Solid} {V : Fin P.pts.length → Fin 3 → ℝ} (hV : P.Between V) (i : Fin 3) {S : Symmetry} {T : List Region} {c : ℕ} {b : Box} {fuel D : ℕ}
    (h : check (P.chart i) S T c b fuel D = true) : Covered (fun j => V j ∘ shift i) S T c b :=
  (check_sound_between (hV.chart i) h).congr (finCongr (P.chart_length i).symm) fun _ => rfl

/-- The same for the solid itself, from the claim for the solid with shifted coordinates. -/
theorem Covered.of_chart {P : Solid} {i : Fin 3} {S : Symmetry} {T : List Region} {c : ℕ} {b : Box} (h : Covered (P.chart i).vert S T c b) :
    Covered (fun j => P.vert j ∘ shift i) S T c b := by
  have e : ∀ j, (P.chart i).vert j = P.vert (j.cast (P.chart_length i)) ∘ shift i := fun j => by
    rw [Solid.vert_eq, congrArg (pick · j) (P.chart_pts i), pick_map, ← vec_shift, Solid.vert_eq]; rfl
  exact h.congr (finCongr (P.chart_length i).symm) fun j => e _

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
theorem exists_pose_chart {J : Type*} {V : J → Fin 3 → ℝ} {r : ℝ → ℝ → Prop} (hr : Homogeneous r) {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r V n R) :
    ∃ (i : Fin 3) (p q : ℝ), |p| ≤ 1 ∧ |q| ≤ 1 ∧ ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧ 0 < qsq (tq c 1 x y z) (uv c 1 x y z) ∧
      Inside r (fun j => V j ∘ shift i) ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧
      qsq (tq c 1 x y z) (uv c 1 x y z) • R.submatrix (shift i) (shift i) = turnMat (tq c 1 x y z) (uv c 1 x y z) := by
  obtain ⟨i, l, p, q, hl, hp, hq, hv⟩ := exists_view_chart n hn
  have h1 := (h.perm (shift i)).smul hl
  rw [hv] at h1
  obtain ⟨q₀, u, hpos, hQ⟩ := exists_quaternion _ (submatrix_mem hR (shift i))
  obtain ⟨c, hc4, x, y, z, hx, hy, hz, _, hpos, hQ⟩ := (inChart_four hpos).pose hpos hQ
  exact ⟨i, p, q, hp, hq, c, hc4, x, y, z, hx, hy, hz, hpos, h1.inside hr hpos hQ, hQ⟩

end Compact

end
