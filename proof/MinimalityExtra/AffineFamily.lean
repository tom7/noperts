module

public import MinimalityExtra.ContactMirror
public import MinimalityExtra.LexView
public import Minimality.CornerFrame

/-!
# A passage with contacts on any segment, and tools for the family of the Septopert

The solid of the family has the vertices `0`, `a`, `b`, `c` and `z a + x b + x c`, `x a + z b + x c`, `x a + x b + z c`, where `a`, `b`, `c` is any basis of the space.
The theorem about it is in `AffineFamilySkew`.

- `isRupert_of_any_segment`: a copy with contacts on a segment, for example between two adjacent corners of the outline.
- `det_view`, `det_tilt`, `inner_view`: determinants and inner products in the basis.
- `under_quad`, `under_bottom`: points inside a quadrilateral shadow.
- `solid`: the seven vertices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.AffineFamily

open ContactPassage ContactMirror
open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)

/-! ## Contacts on a segment that can be a side of the outline -/

/-- **A passage with contacts on any segment.** As `ContactPassage.isRupert_of_segment`, but the segment can be on the boundary of the shadow, for example between two adjacent corners.
Instead of the middle of the segment being inside, the solid must have interior points. -/
theorem isRupert_of_any_segment {V : Finset ℝ³} {w p q : ℝ³} {g : ℝ³ → ℝ³} (hg : Isometry g) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hp : p ∈ convexHull ℝ (V : Set ℝ³)) (hq : q ∈ convexHull ℝ (V : Set ℝ³)) (h : ∀ x ∈ V, g x ∈ segment ℝ p q ∨ Under V w (g x)) : IsRupert V := by
  obtain ⟨z, hz⟩ := hV
  -- points of the solid next to `z`, in every direction
  have near : ∀ n : ℝ³, ∃ ε : ℝ, 0 < ε ∧ z + ε • n ∈ interior (convexHull ℝ (V : Set ℝ³)) := fun n => by
    have ht : Tendsto (fun ε : ℝ => z + ε • n) (𝓝[>] 0) (𝓝 z) := tendsto_view z n
    obtain ⟨ε, h1, h2⟩ := ((ht.eventually (isOpen_interior.mem_nhds hz)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  -- a second end `q'`, different from `p`
  obtain ⟨q', hq', hne, hs⟩ : ∃ q' ∈ convexHull ℝ (V : Set ℝ³), q' - p ≠ 0 ∧ segment ℝ p q ⊆ segment ℝ p q' := by
    by_cases hpq : q - p = 0
    · rw [sub_eq_zero.1 hpq]
      by_cases hzp : z - p = 0
      · obtain ⟨ε, h1, h2⟩ := near (EuclideanSpace.single 0 1)
        refine ⟨_, interior_subset h2, ?_, by rw [segment_same]; exact Set.singleton_subset_iff.2 (left_mem_segment ℝ _ _)⟩
        rw [add_sub_right_comm, hzp, zero_add]
        exact smul_ne_zero h1.ne' (by simp)
      · exact ⟨z, interior_subset hz, hzp, by rw [segment_same]; exact Set.singleton_subset_iff.2 (left_mem_segment ℝ _ _)⟩
    · exact ⟨q, hq, hpq, subset_rfl⟩
  obtain ⟨m, hm, hc⟩ : ∃ m ∈ convexHull ℝ (V : Set ℝ³), cross (q' - p) (m - p) ≠ 0 := by
    by_cases hzc : cross (q' - p) (z - p) = 0
    · obtain ⟨n, hn, hn0⟩ : ∃ n : ℝ³, n ≠ 0 ∧ ⟪q' - p, n⟫ = 0 := by
        obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ (q' - p))ᗮ) (fun hb => by
          have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (q' - p))
          rw [hb, finrank_span_singleton hne] at h1
          simp at h1)
        exact ⟨n, hn0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hn⟩
      obtain ⟨ε, h1, h2⟩ := near n
      refine ⟨_, interior_subset h2, ?_⟩
      have e : cross (q' - p) (z + ε • n - p) = cross (q' - p) (z - p) + ε • cross (q' - p) n := by
        ext i; fin_cases i <;> simp [cross] <;> ring
      rw [e, hzc, zero_add]
      exact smul_ne_zero h1.ne' (cross_ne_zero hne hn hn0)
    · exact ⟨z, interior_subset hz, hzc⟩
  refine isRupert_of_triangle (w := w) hg hp hq' hm ⟨z, hz⟩ hc fun x hx => (h x hx).imp_left fun h => ?_
  refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) (hs h) <;> simp

/-! ## The basis `a`, `b`, `c` -/

theorem det_view (a b c : ℝ³) (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    Minimality.det3 ((x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c)) ((x₂ • a + y₂ • b + z₂ • c) - (x₀ • a + y₀ • b + z₀ • c)) (a - b) =
      Minimality.det3 a b c * (((x₁ - x₀) + (y₁ - y₀)) * (z₂ - z₀) - (z₁ - z₀) * ((x₂ - x₀) + (y₂ - y₀))) := by
  simp only [Minimality.det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det_tilt (a b c : ℝ³) (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    Minimality.det3 ((x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c)) ((x₂ • a + y₂ • b + z₂ • c) - (x₀ • a + y₀ • b + z₀ • c)) c =
      Minimality.det3 a b c * ((x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀)) := by
  simp only [Minimality.det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem inner_view (a b c u : ℝ³) (x₀ y₀ z₀ x₁ y₁ z₁ : ℝ) :
    ⟪(x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c), u⟫ = (x₁ - x₀) * ⟪a, u⟫ + (y₁ - y₀) * ⟪b, u⟫ + (z₁ - z₀) * ⟪c, u⟫ := by
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]; ring

/-! ## A quadrilateral shadow -/

section Shadow

variable {V : Finset ℝ³} {a b c : ℝ³}

/-- Seen along `a - u b`, a point with the screen coordinates `(X, Y)` is strictly inside the quadrilateral `(0, 0)`, `(1, 0)`, `(A, B)`, `(0, 1)`. -/
theorem under_quad (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {u r₀ β₀ B r β Y : ℝ}
    (hD : r₀ • a + β₀ • b + B • c ∈ V) (hA : 0 < β₀ + r₀ * u) (hB : 0 < B) (hAB : 1 < β₀ + r₀ * u + B) (hX : 0 < β + r * u) (hY : 0 < Y)
    (e1 : B * (β + r * u) + (1 - (β₀ + r₀ * u)) * Y < B) (e2 : (1 - B) * (β + r * u) + (β₀ + r₀ * u) * Y < β₀ + r₀ * u) :
    Under V (a - u • b) (r • a + β • b + Y • c) := by
  obtain ⟨z, hz⟩ := interior_nonempty h0 ha hb hc (by simpa using hdet)
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hdet z
  obtain ⟨A, hAd⟩ : ∃ A, A = β₀ + r₀ * u := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = β + r * u := ⟨_, rfl⟩
  rw [← hAd] at hA hAB e1 e2
  rw [← hXd] at hX e1 e2
  have hS : 0 < A + B - 1 := by linarith only [hAB]
  obtain ⟨t, t1, t2⟩ : ∃ t, max 0 ((X + Y - 1) / (A + B - 1)) < t ∧ t < min (X / A) (Y / B) := by
    refine exists_between (max_lt (lt_min (by positivity) (by positivity)) (lt_min ?_ ?_))
    · rw [div_lt_div_iff₀ hS hA]; linarith
    · rw [div_lt_div_iff₀ hS hB]; linarith
  rw [max_lt_iff, div_lt_iff₀ hS] at t1
  rw [lt_min_iff, lt_div_iff₀ hA, lt_div_iff₀ hB] at t2
  refine under_of_combo (k := ![0, b, c, r₀ • a + β₀ • b + B • c]) (c := ![1 - X - Y + t * (A + B - 1), X - t * A, Y - t * B, t])
    (a := ![1 - (z1 + z0 * u) - z2, z1 + z0 * u, z2, 0]) (r := -z0) (s := t * r₀ - r) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ h0, subset_convexHull ℝ _ hb, subset_convexHull ℝ _ hc, subset_convexHull ℝ _ hD]
  · intro i; fin_cases i
    · change 0 < 1 - X - Y + t * (A + B - 1)
      linarith only [t1.2]
    · change 0 < X - t * A
      linarith [t2.1]
    · change 0 < Y - t * B
      linarith [t2.2]
    · exact t1.1
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hz']; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hAd, hXd]; module

/-- A point on the lowest side of the quadrilateral moves inside if the view is tilted from `a - u b` toward `-c`. -/
theorem under_bottom (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {u r₀ β₀ B r β : ℝ}
    (hD : r₀ • a + β₀ • b + B • c ∈ V) (hA : 0 < β₀ + r₀ * u) (hB : 0 < B) (hAB : 1 < β₀ + r₀ * u + B) (hr : 0 < r)
    (hX : 0 < β + r * u) (hX1 : β + r * u < 1) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), Under V (a - u • b + v • -c) (r • a + β • b) := by
  obtain ⟨X, hXd⟩ : ∃ X, X = β + r * u := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = β₀ + r₀ * u := ⟨_, rfl⟩
  have k1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), B * X + (1 - A) * h < B := by
    have : Tendsto (fun h : ℝ => B * X + (1 - A) * h) (𝓝 0) (𝓝 (B * X + (1 - A) * 0)) := (by fun_prop : Continuous fun h : ℝ => B * X + (1 - A) * h).tendsto 0
    exact (this.eventually_lt_const (by nlinarith only [hB, hX1, hXd])).filter_mono nhdsWithin_le_nhds
  have k2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 - B) * X + A * h < A := by
    have : Tendsto (fun h : ℝ => (1 - B) * X + A * h) (𝓝 0) (𝓝 ((1 - B) * X + A * 0)) := (by fun_prop : Continuous fun h : ℝ => (1 - B) * X + A * h).tendsto 0
    refine (this.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
    rcases le_or_gt B 1 with h | h <;> nlinarith only [hA, hB, hAB, hX, hX1, hXd, hAd]
  obtain ⟨h, ⟨h1, h2⟩, hh : 0 < h⟩ := ((k1.and k2).and self_mem_nhdsWithin).exists
  have hM : Under V (a - u • b) ((0 : ℝ) • a + X • b + h • c) := by
    refine under_quad hdet h0 ha hb hc hD hA hB hAB (by simpa [hXd] using hX) hh ?_ ?_
    · rw [← hAd]; simpa using h1
    · rw [← hAd]; simpa using h2
  have hXV : X • b ∈ convexHull ℝ (V : Set ℝ³) := by
    have := (convex_convexHull ℝ (V : Set ℝ³)) (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ hb) (show 0 ≤ 1 - X by linarith) (show 0 ≤ X by linarith) (by ring)
    simpa using this
  filter_upwards [hM.eventually (tendsto_view (a - u • b) (-c)) tendsto_const_nhds, Ioo_mem_nhdsGT (show (0 : ℝ) < h / r by positivity)] with v hv hv'
  have e : r * v / h * h = r * v := div_mul_cancel₀ _ hh.ne'
  have hv2 : v * r < h := (lt_div_iff₀ hr).1 hv'.2
  refine Under.shift (r := -r) ?_
  have := hv.combo hXV (s := r * v / h) (div_pos (mul_pos hr hv'.1) hh) ((div_le_one hh).2 (by linarith))
  convert this using 1
  rw [hXd]
  linear_combination (norm := module) (-e) • c

end Shadow

/-! ## The solid -/

section Solid

variable {a b c : ℝ³} {x z : ℝ}

/-- The seven vertices. -/
noncomputable def solid (a b c : ℝ³) (x z : ℝ) : Finset ℝ³ :=
  {0, a, b, c, z • a + x • b + x • c, x • a + z • b + x • c, x • a + x • b + z • c}

theorem solid_swap (a b c : ℝ³) (x z : ℝ) : solid b a c x z = solid a b c x z := by
  rw [solid, solid, add_comm (z • b), add_comm (x • b), add_comm (x • b)]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem solid_rotate (a b c : ℝ³) (x z : ℝ) : solid b c a x z = solid a b c x z := by
  rw [solid, solid, show z • b + x • c + x • a = x • a + z • b + x • c by abel, show x • b + z • c + x • a = x • a + x • b + z • c by abel,
    show x • b + x • c + z • a = z • a + x • b + x • c by abel]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end Solid

end MinimalityExtra.AffineFamily

end
