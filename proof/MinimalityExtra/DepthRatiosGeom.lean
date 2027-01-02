module

public import MinimalityExtra.DepthRatios

@[expose] public section

/-!
# Sign splitting by `z` and open-interval persistence of affine rows (Task 37)

Supports `7f/review-shift/REPORT.md#why-hit2-opens-immediately` and
`TASKS.md#37-bound-the-depth-ratios`:

1. `divided_row_sign_split`: For `z ≠ 0`, `0 < z * v` iff either
   `(0 < z ∧ 0 < v)` or `(z < 0 ∧ v < 0)`.
2. `divide_by_abs_preserves_sign`: Dividing a real expression by `|z|` (`z ≠ 0`)
   preserves strict positivity identically.
3. `zero_depth_row_indep_lambda`: At a depth-zero corner (`z = 0`), the
   perturbed slack `0 * (a + λ * b) + δ * r` equals `δ * r`, independent of `λ`.
4. `affine_rows_open_interval`: If a finite family of affine rows
   `c i + λ * a i` is strictly positive at `λ₀`, then there exists `ε > 0`
   such that every `λ ∈ (λ₀ - ε, λ₀ + ε)` keeps all rows strictly positive!
-/

namespace MinimalityExtra.DepthRatiosGeom

/-- **Sign split by `z ≠ 0`:** -/
theorem divided_row_sign_split {z v : ℝ} (hz : z ≠ 0) :
    0 < z * v ↔ (0 < z ∧ 0 < v) ∨ (z < 0 ∧ v < 0) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · constructor
    · intro hm; exact Or.inr ⟨hneg, by nlinarith⟩
    · rintro (⟨hp, _⟩ | ⟨_, hv⟩)
      · linarith
      · exact mul_pos_of_neg_of_neg hneg hv
  · constructor
    · intro hm; exact Or.inl ⟨hpos, by nlinarith⟩
    · rintro (⟨_, hv⟩ | ⟨hn, _⟩)
      · exact mul_pos hpos hv
      · linarith

/-- **Dividing by `|z|` (`z ≠ 0`) preserves strict positivity identically:** -/
theorem div_abs_pos_iff {z v : ℝ} (hz : z ≠ 0) :
    0 < v / |z| ↔ 0 < v :=
  div_pos_iff_of_pos_right (abs_pos.mpr hz)

/-- **Depth-zero row is completely independent of `λ`:** -/
theorem zero_depth_row_indep_lambda (a b lam δ r : ℝ) :
    0 * (a + lam * b) + δ * r = δ * r := by
  ring

/-- **Open interval persistence for a finite family of strict affine rows:**
If `∀ i : Fin m, 0 < c i + lam₀ * a i`, then there exists `ε > 0` such that
`∀ lam, |lam - lam₀| < ε → ∀ i : Fin m, 0 < c i + lam * a i`. -/
theorem affine_rows_open_interval {m : ℕ}
    (c a : Fin m → ℝ) (lam₀ : ℝ)
    (hpos : ∀ i : Fin m, 0 < c i + lam₀ * a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lam : ℝ, |lam - lam₀| < ε →
      ∀ i : Fin m, 0 < c i + lam * a i := by
  by_cases hm : m = 0
  · exact ⟨1, one_pos, fun _ _ i => (by have := i.isLt; omega : False).elim⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let M : ℝ := (Finset.univ : Finset (Fin m)).sup' hne (fun i => |a i|) + 1
    let g : ℝ := (Finset.univ : Finset (Fin m)).inf' hne (fun i => c i + lam₀ * a i)
    have hM : 0 < M := by
      have h0 : 0 ≤ (Finset.univ : Finset (Fin m)).sup' hne (fun i => |a i|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |a i|)
          (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hm⟩))
      linarith
    have hg : 0 < g := (Finset.lt_inf'_iff hne).mpr fun i _ => hpos i
    refine ⟨g / M, div_pos hg hM, fun lam hlam i => ?_⟩
    have hai : |a i| ≤ M := by
      have := Finset.le_sup' (fun i => |a i|) (Finset.mem_univ i)
      linarith
    have hgi : g ≤ c i + lam₀ * a i :=
      Finset.inf'_le (fun i => c i + lam₀ * a i) (Finset.mem_univ i)
    have hmul : |lam - lam₀| * M < g := (lt_div_iff₀ hM).mp hlam
    have hbound : -(|lam - lam₀| * |a i|) ≤ (lam - lam₀) * a i := by
      have h1 : |(lam - lam₀) * a i| = |lam - lam₀| * |a i| := abs_mul _ _
      linarith [neg_abs_le ((lam - lam₀) * a i)]
    have hnn : 0 ≤ |lam - lam₀| := abs_nonneg _
    nlinarith

end MinimalityExtra.DepthRatiosGeom
