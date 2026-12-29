module

public import MinimalityExtra.AffineFamily

/-!
# Solids with two parallel triangles and a tip

The solid has the tip `0`, the triangle `a`, `b`, `c`, and the smaller, reversed triangle `H - m a`, `H - m b`, `H - m c` with `H = h₀ a + h₁ b + h₂ c`.

- `isRupert_of_small`: if `m < 1 / 2`, then there is a view with the triangular shadow `a b c`.
- `isRupert_of_acute`: if one angle at the tip is acute, then there is a view along an edge at the tip where it is unimodal.
- `isRupert_of_not_perp`: if `a - b` is not perpendicular to `c`, then there is a view along the parallel chords where it is unimodal.
- `isRupert_of_reflection`: the reflection that fixes `0` and `c` and exchanges the directions of `a` and `b`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelTriangles

open ContactPassage ContactMirror AffineFamily
open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)

variable {a b c : ℝ³} {h₀ h₁ h₂ m : ℝ}

/-- The seven vertices. -/
noncomputable def solid (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : Finset ℝ³ :=
  {0, a, b, c, (h₀ - m) • a + h₁ • b + h₂ • c, h₀ • a + (h₁ - m) • b + h₂ • c, h₀ • a + h₁ • b + (h₂ - m) • c}

theorem solid_swap (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : solid b a c h₁ h₀ h₂ m = solid a b c h₀ h₁ h₂ m := by
  rw [solid, solid, add_comm ((h₁ - m) • b), add_comm (h₁ • b), add_comm (h₁ • b)]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem solid_rotate (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : solid b c a h₁ h₂ h₀ m = solid a b c h₀ h₁ h₂ m := by
  rw [solid, solid, show (h₁ - m) • b + h₂ • c + h₀ • a = h₀ • a + (h₁ - m) • b + h₂ • c by abel,
    show h₁ • b + (h₂ - m) • c + h₀ • a = h₀ • a + h₁ • b + (h₂ - m) • c by abel,
    show h₁ • b + h₂ • c + (h₀ - m) • a = (h₀ - m) • a + h₁ • b + h₂ • c by abel]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem det3_rotate (h : det3 a b c ≠ 0) : det3 b c a ≠ 0 := fun h0 => h (by simp only [det3] at h0 ⊢; linarith)

theorem det3_swap (h : det3 a b c ≠ 0) : det3 b a c ≠ 0 := fun h0 => h (by simp only [det3] at h0 ⊢; linarith)

theorem solid_interior (hdet : det3 a b c ≠ 0) : (interior (convexHull ℝ (solid a b c h₀ h₁ h₂ m : Set ℝ³))).Nonempty :=
  interior_nonempty (a := 0) (b := a) (c := b) (d := c) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simpa using hdet)

/-! ## A triangular shadow -/

/-- **A small second triangle.** If `m < 1 / 2`, then the shadow along a suitable direction between `a`, `b`, `c` is the triangle `a b c`, and all other vertices are strictly inside. -/
theorem isRupert_of_small (hdet : det3 a b c ≠ 0) (hm0 : 0 < m) (hm : m < 1 / 2) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) :
    IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨z, hz⟩ := solid_interior (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) (m := m) hdet
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hdet z
  have ma : a ∈ convexHull ℝ (solid a b c h₀ h₁ h₂ m : Set ℝ³) := subset_convexHull ℝ _ (by simp [solid])
  have mb : b ∈ convexHull ℝ (solid a b c h₀ h₁ h₂ m : Set ℝ³) := subset_convexHull ℝ _ (by simp [solid])
  have mc : c ∈ convexHull ℝ (solid a b c h₀ h₁ h₂ m : Set ℝ³) := subset_convexHull ℝ _ (by simp [solid])
  obtain ⟨N, hN⟩ : ∃ N, N = h₀ + h₁ + h₂ - 3 * m := ⟨_, rfl⟩
  have hN0 : 0 < N := by linarith
  -- barycentric coordinates in the triangle
  have key : ∀ x y w : ℝ, 0 < x * N - (x + y + w - 1) * (h₀ - m) → 0 < y * N - (x + y + w - 1) * (h₁ - m) → 0 < w * N - (x + y + w - 1) * (h₂ - m) →
      Under (solid a b c h₀ h₁ h₂ m) ((h₀ - m) • a + (h₁ - m) • b + (h₂ - m) • c) (x • a + y • b + w • c) := by
    intro x y w k0 k1 k2
    have e : ∀ x y w : ℝ, (x * N - (x + y + w - 1) * (h₀ - m)) / N + (y * N - (x + y + w - 1) * (h₁ - m)) / N + (w * N - (x + y + w - 1) * (h₂ - m)) / N = 1 := by
      intro x y w; field_simp; rw [hN]; ring
    refine under_of_combo (k := ![a, b, c]) (c := ![(x * N - (x + y + w - 1) * (h₀ - m)) / N, (y * N - (x + y + w - 1) * (h₁ - m)) / N, (w * N - (x + y + w - 1) * (h₂ - m)) / N])
      (a := ![(z0 * N - (z0 + z1 + z2 - 1) * (h₀ - m)) / N, (z1 * N - (z0 + z1 + z2 - 1) * (h₁ - m)) / N, (z2 * N - (z0 + z1 + z2 - 1) * (h₂ - m)) / N])
      (r := -((z0 + z1 + z2 - 1) / N)) (s := -((x + y + w - 1) / N)) ?_ ?_ ?_ ?_ hz ?_ ?_
    · intro i; fin_cases i
      exacts [ma, mb, mc]
    · intro i; fin_cases i
      exacts [div_pos k0 hN0, div_pos k1 hN0, div_pos k2 hN0]
    · simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using e x y w
    · simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using e z0 z1 z2
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hz']; match_scalars <;> field_simp <;> ring
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      match_scalars <;> field_simp <;> ring
  have q0 := mul_pos (sub_pos.2 h0) (show 0 < 1 - 2 * m by linarith)
  have q1 := mul_pos (sub_pos.2 h1) (show 0 < 1 - 2 * m by linarith)
  have q2 := mul_pos (sub_pos.2 h2) (show 0 < 1 - 2 * m by linarith)
  have p := mul_pos hm0 hN0
  refine isRupert_of_triangle (w := (h₀ - m) • a + (h₁ - m) • b + (h₂ - m) • c) isometry_id ma mb mc ⟨z, hz⟩ ?_ fun x hx => ?_
  · intro h
    refine hdet ?_
    have h3 := congrArg (fun v : ℝ³ => v 0) h
    have h4 := congrArg (fun v : ℝ³ => v 1) h
    have h5 := congrArg (fun v : ℝ³ => v 2) h
    simp [cross] at h3 h4 h5
    simp only [det3]
    linear_combination a 0 * h3 + a 1 * h4 + a 2 * h5
  · simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right
      simpa using key 0 0 0 (by linarith) (by linarith) (by linarith)
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inr (key _ _ _ (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]))
    · exact .inr (key _ _ _ (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]))
    · exact .inr (key _ _ _ (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]) (by rw [hN] at *; nlinarith only [q0, q1, q2, p]))

/-! ## The reflection that fixes an edge -/

/-- The three points `0`, `c`, `α a + β b + γ c` are not on a line. -/
theorem cross_ne (hdet : det3 a b c ≠ 0) {α β γ : ℝ} (h : β ≠ 0) : cross (c - 0) (α • a + β • b + γ • c - 0) ≠ 0 := by
  intro h0
  refine hdet ?_
  have h3 := congrArg (fun v : ℝ³ => v 0) h0
  have h4 := congrArg (fun v : ℝ³ => v 1) h0
  have h5 := congrArg (fun v : ℝ³ => v 2) h0
  simp [cross] at h3 h4 h5
  refine (mul_eq_zero.1 (?_ : β * det3 a b c = 0)).resolve_left h
  simp only [det3]
  linear_combination -(a 0 * h3 + a 1 * h4 + a 2 * h5)

/-- The five points of the copy that are not contacts, seen along `a - u b`, where `q = 1 - u` and `d = (1 - q) / q`. -/
theorem under_reflected (hdet : det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h2' : h₂ < 1) (hs : 1 < h₁ + h₂)
    {d q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hdq : (1 + d) * q = 1) (hD : h₀ * q ≤ h₁ + (h₀ - m) * (1 - q)) :
    Under (solid a b c h₀ h₁ h₂ m) (a - (1 - q) • b) ((h₁ + (h₀ + h₁ - m) * d) • a + (h₀ - m - (h₀ + h₁ - m) * d) • b + h₂ • c) ∧
    (h₀ * q < h₁ + (h₀ - m) * (1 - q) →
      Under (solid a b c h₀ h₁ h₂ m) (a - (1 - q) • b) ((h₁ - m + (h₀ + h₁ - m) * d) • a + (h₀ - (h₀ + h₁ - m) * d) • b + h₂ • c)) ∧
    Under (solid a b c h₀ h₁ h₂ m) (a - (1 - q) • b) ((h₁ + (h₀ + h₁) * d) • a + (h₀ - (h₀ + h₁) * d) • b + (h₂ - m) • c) := by
  have m0 : (0 : ℝ³) ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have ma : a ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mb : b ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mc : c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mD : (h₀ - m) • a + h₁ • b + h₂ • c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have k1 : 0 ≤ (h₀ - m) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 < h₀ * q := mul_pos (by linarith) hq0
  have k3 : 0 < (h₀ - m) * q := mul_pos (by linarith) hq0
  have k4 : 0 < m * q := mul_pos hm hq0
  have k5 : h₀ * q < 1 := by nlinarith only [hm, h0', hq1, k1]
  have e1 : h₀ - m - (h₀ + h₁ - m) * d + (h₁ + (h₀ + h₁ - m) * d) * (1 - q) = (h₀ - m) * q := by linear_combination (-(h₀ + h₁ - m)) * hdq
  have e2 : h₀ - (h₀ + h₁ - m) * d + (h₁ - m + (h₀ + h₁ - m) * d) * (1 - q) = h₀ * q := by linear_combination (-(h₀ + h₁ - m)) * hdq
  have e3 : h₀ - (h₀ + h₁) * d + (h₁ + (h₀ + h₁) * d) * (1 - q) = h₀ * q := by linear_combination (-(h₀ + h₁)) * hdq
  obtain ⟨X, hX⟩ : ∃ X, X = h₁ + (h₀ - m) * (1 - q) := ⟨_, rfl⟩
  have hX0 : 0 < X := by linarith
  have quad := fun (r β Y : ℝ) => under_quad hdet m0 ma mb mc (u := 1 - q) (r₀ := h₀ - m) (β₀ := h₁) (B := h₂) (r := r) (β := β) (Y := Y) mD (by linarith) (by linarith) (by linarith)
  rw [← hX] at quad hD ⊢
  refine ⟨quad _ _ _ (by rw [e1]; exact k3) (by linarith) ?_ ?_, fun hD' => quad _ _ _ (by rw [e2]; exact k2) (by linarith) ?_ ?_,
    quad _ _ _ (by rw [e3]; exact k2) (by linarith) ?_ ?_⟩
  · rw [e1]; nlinarith only [hm, h2, k4, hD]
  · rw [e1]; nlinarith only [h2', k4, hD]
  · rw [e2]; nlinarith only [hm, h2, hD, hD']
  · rw [e2]; nlinarith only [h2', hD']
  · rw [e3]; linarith only [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 hD), mul_pos hm (sub_pos.2 k5)]
  · rw [e3]; linarith only [mul_nonneg (sub_nonneg.2 h2'.le) (sub_nonneg.2 hD), mul_pos hm hX0]

/-- **The reflection that fixes `0` and `c`.** Suppose that `a - b` is perpendicular to `c`, and that `b` is not shorter than `a`. The reflection moves `a` and `b` along their line. If the coefficient of `a` is not much
larger than that of `b`, then the copy fits, with contacts at `0`, `c` and at most one more vertex. -/
theorem isRupert_of_reflection_aux (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hab : ‖a‖ ≤ ‖b‖) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂)
    (h0' : h₀ < 1) (h2' : h₂ < 1) (hs : 1 < h₁ + h₂) (hD : (h₀ - h₁) * ‖b - a‖ ^ 2 ≤ (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2)) (hne : ‖a‖ ≠ ‖b‖ ∨ h₀ ≠ h₁) :
    IsRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  have hba : b - a ≠ 0 := fun h => hdet (by rw [sub_eq_zero.1 h]; simp only [det3]; ring)
  have hn : 0 < ‖b - a‖ ^ 2 := by have := norm_pos_iff.2 hba; positivity
  obtain ⟨d, hdd⟩ : ∃ d, d = (‖b‖ ^ 2 - ‖a‖ ^ 2) / ‖b - a‖ ^ 2 := ⟨_, rfl⟩
  have hdn : d * ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by rw [hdd]; exact div_mul_cancel₀ _ hn.ne'
  have hd0 : 0 ≤ d := by
    rw [hdd]; refine div_nonneg ?_ hn.le
    nlinarith only [hab, norm_nonneg a]
  have hdz : d = 0 → ‖a‖ = ‖b‖ := fun h => by
    rw [h, zero_mul] at hdn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hD1 : h₀ - h₁ ≤ (h₀ + h₁ - m) * d := by
    refine le_of_mul_le_mul_right ?_ hn
    rw [mul_assoc, hdn]; exact hD
  -- the reflection
  let g := (ℝ ∙ (b - a))ᗮ.reflection
  have gn : g (b - a) = -(b - a) := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have gc : g c = c := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hc, sub_self])
  have gs : g (a + b - d • (b - a)) = a + b - d • (b - a) := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hdn,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring)
  have g1 : g a + g b = a + b - (2 * d) • (b - a) := by
    rw [map_sub, map_smul, gn, map_add] at gs
    linear_combination (norm := module) gs
  have g2 : g b - g a = -(b - a) := by rw [← map_sub]; exact gn
  have ga : g a = d • a + (1 - d) • b := by linear_combination (norm := module) (1 / 2 : ℝ) • g1 - (1 / 2 : ℝ) • g2
  have gb : g b = (1 + d) • a + (-d) • b := by linear_combination (norm := module) (1 / 2 : ℝ) • g1 + (1 / 2 : ℝ) • g2
  -- the direction
  have hd1 : 0 < 1 + d := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + d)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 hd1
  have hdq : (1 + d) * q = 1 := by rw [hq]; exact mul_inv_cancel₀ hd1.ne'
  have hq1 : q ≤ 1 := by nlinarith only [hm, h0, h0', hd0, hq0, hdq]
  have hDq : h₁ + (h₀ - m) * (1 - q) - h₀ * q = q * ((h₀ + h₁ - m) * d - (h₀ - h₁)) := by linear_combination (-(h₀ + h₁ - m)) * hdq
  obtain ⟨E1, E2, E3⟩ := under_reflected hdet hm h0 h1 h2 h0' h2' hs hq0 hq1 hdq
    (by linarith only [hDq, mul_nonneg hq0.le (sub_nonneg.2 hD1)])
  have m0 : (0 : ℝ³) ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have ma : a ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mb : b ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mc : c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mD : (h₀ - m) • a + h₁ • b + h₂ • c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have ht := tendsto_view (a - (1 - q) • b) (-b)
  have E2' : ∀ᶠ e in 𝓝[>] (0 : ℝ), h₀ - h₁ < (h₀ + h₁ - m) * d →
      Under (solid a b c h₀ h₁ h₂ m) (a - (1 - q) • b + e • -b) ((h₁ - m + (h₀ + h₁ - m) * d) • a + (h₀ - (h₀ + h₁ - m) * d) • b + h₂ • c) := by
    by_cases h : h₀ - h₁ < (h₀ + h₁ - m) * d
    · exact ((E2 (by linarith only [hDq, mul_pos hq0 (sub_pos.2 h)])).eventually ht tendsto_const_nhds).mono fun _ h _ => h
    · exact .of_forall fun _ h' => absurd h' h
  obtain ⟨e, ⟨⟨F1, F2⟩, F3⟩, he0, heq⟩ := (((E1.eventually ht tendsto_const_nhds).and E2').and (E3.eventually ht tendsto_const_nhds)).and (Ioo_mem_nhdsGT hq0) |>.exists
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - q + e := ⟨_, rfl⟩
  have hw : a - (1 - q) • b + e • -b = a - u • b := by rw [hu]; module
  rw [hw] at F1 F2 F3
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hud : (1 + d) * u = d + (1 + d) * e := by rw [hu]; linear_combination -hdq
  have he1 : 0 < (1 + d) * e := mul_pos hd1 he0
  have hu2 : (1 + d) * u < 1 + d := by nlinarith only [hm, h0, h0', hd0, hdq, heq, hud]
  have X1 : 0 < h₁ + (h₀ - m) * u := by have := mul_pos (sub_pos.2 h0) hu0; linarith
  have X2 : 1 < h₁ + (h₀ - m) * u + h₂ := by have := mul_pos (sub_pos.2 h0) hu0; linarith
  have hv := tendsto_view (a - u • b) (-c)
  have G1 : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < d → Under (solid a b c h₀ h₁ h₂ m) (a - u • b + v • -c) (d • a + (1 - d) • b) := by
    by_cases h : 0 < d
    · have : 0 < d * (1 - u) := mul_pos h (by linarith)
      have h3 : 0 < 1 - d + d * u := by
        have : 0 < (1 + d) * (1 - d + d * u) := by
          have := mul_pos h he1
          nlinarith only [hm, h0, h0', hn, hdn, hud, this]
        exact pos_of_mul_pos_right this hd1.le
      exact (under_bottom hdet m0 ma mb mc mD X1 (by linarith) X2 h h3 (by linarith)).mono fun _ h _ => h
    · exact .of_forall fun _ h' => absurd h' h
  have G2 := under_bottom hdet m0 ma mb mc mD X1 (by linarith) X2 (r := 1 + d) (β := -d) hd1 (by linarith) (by linarith)
  have F2' : ∀ᶠ v in 𝓝[>] (0 : ℝ), h₀ - h₁ < (h₀ + h₁ - m) * d →
      Under (solid a b c h₀ h₁ h₂ m) (a - u • b + v • -c) ((h₁ - m + (h₀ + h₁ - m) * d) • a + (h₀ - (h₀ + h₁ - m) * d) • b + h₂ • c) := by
    by_cases h : h₀ - h₁ < (h₀ + h₁ - m) * d
    · exact ((F2 h).eventually hv tendsto_const_nhds).mono fun _ h _ => h
    · exact .of_forall fun _ h' => absurd h' h
  obtain ⟨v, ⟨⟨⟨I1, I2⟩, I3⟩, I4⟩, I5⟩ := ((((G1.and G2).and (F1.eventually hv tendsto_const_nhds)).and F2').and (F3.eventually hv tendsto_const_nhds)).exists
  -- the third contact
  obtain ⟨p, hp, hpc, hpd, hpD⟩ : ∃ p ∈ solid a b c h₀ h₁ h₂ m, cross (c - 0) (p - 0) ≠ 0 ∧ (d = 0 → p = b) ∧
      ((h₀ + h₁ - m) * d = h₀ - h₁ → p = (h₀ - m) • a + h₁ • b + h₂ • c) := by
    by_cases h : d = 0
    · refine ⟨b, mb, by simpa using cross_ne hdet (α := 0) (β := 1) (γ := 0) one_ne_zero, fun _ => rfl, fun h' => ?_⟩
      rw [h, mul_zero] at h'
      exact (hne.elim (fun h1 => h1 (hdz h)) fun h1 => h1 (by linarith only [h'])).elim
    · exact ⟨_, mD, cross_ne hdet (by linarith), fun h' => absurd h' h, fun _ => rfl⟩
  refine isRupert_of_triangle (w := a - u • b + v • -c) g.isometry (p₀ := 0) (p₁ := c) (p₂ := p) (subset_convexHull ℝ _ m0)
    (subset_convexHull ℝ _ mc) (subset_convexHull ℝ _ hp) (solid_interior hdet) hpc fun y hy => ?_
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by rw [map_zero]; exact subset_convexHull ℝ _ (by simp))
  · rcases hd0.eq_or_lt with h | h
    · refine .inl (subset_convexHull ℝ _ ?_)
      rw [ga, hpd h.symm, ← h]; simp
    · exact .inr (by rw [ga]; exact I1 h)
  · exact .inr (by rw [gb]; exact I2)
  · exact .inl (by rw [gc]; exact subset_convexHull ℝ _ (by simp))
  · refine .inr ?_
    convert I3 using 1
    simp only [map_add, map_smul, ga, gb, gc]; module
  · have e2 : g (h₀ • a + (h₁ - m) • b + h₂ • c) = (h₁ - m + (h₀ + h₁ - m) * d) • a + (h₀ - (h₀ + h₁ - m) * d) • b + h₂ • c := by
      simp only [map_add, map_smul, ga, gb, gc]; module
    rw [e2]
    rcases hD1.eq_or_lt with h | h
    · refine .inl (subset_convexHull ℝ _ ?_)
      rw [hpD h.symm, ← h, show h₁ - m + (h₀ - h₁) = h₀ - m by ring, sub_sub_cancel]; simp
    · exact .inr (I4 h)
  · refine .inr ?_
    convert I5 using 1
    simp only [map_add, map_smul, ga, gb, gc]; module

/-- **The reflection that fixes `0` and `c`**, for all `m`. If `m < 1 / 2`, then there is a triangular shadow. -/
theorem isRupert_of_reflection (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hab : ‖a‖ ≤ ‖b‖) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂)
    (h0' : h₀ < 1) (h2' : h₂ < 1) (hD : (h₀ - h₁) * ‖b - a‖ ^ 2 ≤ (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2))
    (hne : ‖a‖ ≠ ‖b‖ ∨ h₀ ≠ h₁) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  rcases lt_or_ge m (1 / 2) with h | h
  · exact isRupert_of_small hdet hm h h0 h1 h2
  · exact isRupert_of_reflection_aux hdet hc hab hm h0 h1 h2 h0' h2' (by linarith) hD hne

end MinimalityExtra.ParallelTriangles

end
