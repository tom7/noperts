module

public import MinimalityExtra.ContactMirror
public import MinimalityExtra.LexView
public import Minimality.CornerFrame

/-!
# Affine images of the family of the Septopert

The solid has the vertices `0`, `a`, `b`, `c` and `z a + x b + x c`, `x a + z b + x c`, `x a + x b + z c`, where `a`, `b`, `c` is any basis of the space.

- `isRupert_of_any_segment`: a copy with contacts on a segment, for example between two adjacent corners of the outline.
- `isLocallyRupert_of_chords`: a view along the parallel chords `a - b` and `A - B`, where it is unimodal. The coefficients of the center of the small triangle are arbitrary.
- `isRupert_of_longer`: the reflection that fixes `0` and `c` and exchanges the directions of `a` and `b`, if `a - b` is perpendicular to `c` and `b` is longer than `a`.
- `rupert_or_symmetric`: together. Either the solid is Rupert, or it has the symmetry of a triangular pyramid.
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

/-! ## A view along two parallel chords -/

section Chords

variable {a b c : ℝ³}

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

theorem chords_aux (hD : 0 < Minimality.det3 a b c) {h₀ h₁ h₂ m : ℝ} (hm : 0 < m) (hm2 : m < h₂) (hs : 1 < h₀ + h₁ - m)
    (hA : 0 < ⟪a, a - b⟫) (hC : ⟪c, a - b⟫ < 0) (hK : h₀ * ⟪a, a - b⟫ + h₁ * ⟪b, a - b⟫ + (h₂ - m) * ⟪c, a - b⟫ < ⟪a, a - b⟫) :
    IsLocallyRupert {(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, (h₀ - m) • a + h₁ • b + h₂ • c, h₀ • a + (h₁ - m) • b + h₂ • c, h₀ • a + h₁ • b + (h₂ - m) • c} := by
  classical
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  let r : ZMod 5 → ℝ³ := ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, h₀ • a + h₁ • b + (h₂ - m) • c,
    (h₀ - m) • a + h₁ • b + h₂ • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c]
  have hu : a - b ≠ 0 := fun h => by rw [h, inner_zero_right] at hA; exact lt_irrefl _ hA
  have L0 : ∀ {x y z : ℝ}, 0 < x → LexPos3 x y z := fun h => Or.inl h
  have L1 : ∀ {x y z : ℝ}, x = 0 → 0 < y → LexPos3 x y z := fun h h' => Or.inr ⟨h, Or.inl h'⟩
  have q1 : 0 < m * (h₂ - m) := mul_pos hm (sub_pos.2 hm2)
  have q2 : 0 < m * (h₀ + h₁ - m - 1) := mul_pos hm (by linarith)
  have q3 : 0 < (h₂ - m) * (h₀ + h₁ - m - 1) := mul_pos (sub_pos.2 hm2) (by linarith)
  have q4 : 0 < m * m := mul_pos hm hm
  refine hasInwardMotion_of_lexView _ (a - b) c 0 hu (k := 5) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [r]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [hm2, hm, q1, q2, q4, hs])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
  · intro y hy hne i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [q1, q2, q4, hm, hm2, hs])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by linarith only [hm, hs])).trans_eq (det_tilt a b c _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [hm, hm2, q1, q2, q4, hs])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by linarith only [q4, hm, q2])).trans_eq (det_tilt a b c _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)
  · have e1 := mul_pos hm hA
    have e2 := mul_pos hm (neg_pos.2 hC)
    refine ⟨1, fun i hi => ?_⟩
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_view a b c _ _ _ _ _ _ _).symm))
    · exact absurd rfl hi
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_view a b c _ _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_view a b c _ _ _ _ _ _ _).symm))
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_view a b c _ _ _ _ _ _ _).symm))

/-- **Two parallel chords and unimodality.** The vertices are `0`, `a`, `b`, `c` and `H - m a`, `H - m b`, `H - m c` with `H = h₀ a + h₁ b + h₂ c`. Look nearly along `a - b`.
The outline is `0`, `c`, `H - m a`, `H - m c`, `a`, and the only peak is `a`. The last hypothesis says that `H - m c` is lower than `a`. -/
theorem isLocallyRupert_of_chords (hD : Minimality.det3 a b c ≠ 0) {h₀ h₁ h₂ m : ℝ} (hm : 0 < m) (hm2 : m < h₂) (hs : 1 < h₀ + h₁ - m)
    (hA : 0 < ⟪a, a - b⟫) (hC : ⟪c, a - b⟫ < 0) (hK : h₀ * ⟪a, a - b⟫ + h₁ * ⟪b, a - b⟫ + (h₂ - m) * ⟪c, a - b⟫ < ⟪a, a - b⟫) :
    IsLocallyRupert {0, a, b, c, (h₀ - m) • a + h₁ • b + h₂ • c, h₀ • a + (h₁ - m) • b + h₂ • c, h₀ • a + h₁ • b + (h₂ - m) • c} := by
  rcases lt_or_gt_of_ne hD with h | h
  · have e : ∀ u v : ℝ³, ⟪-u, -v - -b⟫ = ⟪u, v - b⟫ := fun u v => by rw [show -v - -b = -(v - b) by abel, inner_neg_neg]
    have := chords_aux (a := -a) (b := -b) (c := -c)
      (by rw [show Minimality.det3 (-a) (-b) (-c) = -Minimality.det3 a b c by simp only [Minimality.det3_expand, PiLp.neg_apply]; ring]; linarith)
      hm hm2 hs (by rwa [e]) (by rwa [e]) (by rwa [e, e, e])
    refine Minimality.Frame.isLocallyRupert_neg _ ?_
    convert this using 1
    simp only [Finset.image_insert, Finset.image_singleton, zero_smul, one_smul, smul_neg, neg_add, neg_zero, add_zero, zero_add]
  · simpa only [zero_smul, one_smul, add_zero, zero_add] using chords_aux h hm hm2 hs hA hC hK

end Chords

/-! ## A reflection that fixes an edge -/

section Reflection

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

/-- The direction `a - u b` of the view. -/
theorem exists_direction {x z d : ℝ} (hx : 1 / 2 < x) (hz : 0 < z) (hd0 : 0 < d) (hd1 : d * (2 * x + z - 1) < 1 - x) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ 0 < u - d * (1 - u) ∧ u * (x + z) < 1 - x := by
  have h1 : 0 < 1 + d := by linarith only [hd0]
  have h2 : 0 < x + z := by linarith only [hx, hz]
  obtain ⟨u, u1, u2⟩ : ∃ u, d / (1 + d) < u ∧ u < (1 - x) / (x + z) := exists_between (by rw [div_lt_div_iff₀ h1 h2]; linarith only [hd1])
  have u0 : 0 < u := (div_pos hd0 h1).trans u1
  rw [div_lt_iff₀ h1] at u1
  rw [lt_div_iff₀ h2] at u2
  refine ⟨u, u0, ?_, by linarith, u2⟩
  by_contra h
  linarith only [hx, hz, u2, mul_le_mul_of_nonneg_right (not_lt.1 h) h2.le]

/-- The five points of the copy that are not contacts are strictly inside. -/
theorem under_copy (hdet : det3 a b c ≠ 0) (m0 : (0 : ℝ³) ∈ V) (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) {x z d u : ℝ} (mD : z • a + x • b + x • c ∈ V)
    (hx : 1 / 2 < x) (hz : 0 < z) (hzx : z < x) (hd0 : 0 < d) (u0 : 0 < u) (u3 : u < 1) (w1 : 0 < u - d * (1 - u)) (u2 : u * (x + z) < 1 - x) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), Under V (a - u • b + v • -c) (d • a + (1 - d) • b) ∧ Under V (a - u • b + v • -c) ((1 + d) • a + (-d) • b) ∧
      Under V (a - u • b + v • -c) ((x + (x + z) * d) • a + (z - (x + z) * d) • b + x • c) ∧
      Under V (a - u • b + v • -c) ((z + (x + z) * d) • a + (x - (x + z) * d) • b + x • c) ∧
      Under V (a - u • b + v • -c) ((x + 2 * x * d) • a + (x - 2 * x * d) • b + z • c) := by
  have w2 : 0 < d * (1 - u) := mul_pos hd0 (by linarith only [u3])
  have hx0 : 0 < x := by linarith only [hz, hzx]
  have hx1 : x < 1 := by linarith only [u2, mul_pos u0 (show 0 < x + z by linarith only [hz, hzx])]
  have zu := mul_pos hz u0
  have hA : 0 < x + z * u := by linarith
  have hAB : 1 < x + z * u + x := by linarith
  have ht := tendsto_view (a - u • b) (-c)
  have p1 := mul_pos hx0 w1
  have p2 := mul_pos hz w1
  have p3 := mul_pos hx0 w2
  have p4 := mul_pos hz w2
  have p5 := mul_pos (sub_pos.2 hzx) (sub_pos.2 u3)
  have p6 := mul_pos hz (sub_pos.2 u3)
  have p7 := mul_pos hx0 (sub_pos.2 u3)
  have E1 := under_bottom hdet m0 ma mb mc mD hA hx0 hAB (r := d) (β := 1 - d) hd0 (by linarith) (by linarith)
  have E2 := under_bottom hdet m0 ma mb mc mD hA hx0 hAB (r := 1 + d) (β := -d) (by linarith) (by linarith) (by linarith)
  have E3 : Under V (a - u • b) ((x + (x + z) * d) • a + (z - (x + z) * d) • b + x • c) := by
    have X1 : 0 < z - (x + z) * d + (x + (x + z) * d) * u := by linarith only [p1, p2, p6]
    have X2 : z - (x + z) * d + (x + (x + z) * d) * u < x + z * u := by linarith
    exact under_quad hdet m0 ma mb mc mD hA hx0 hAB X1 hx0 (by linarith [mul_pos hx0 (sub_pos.2 X2)]) (by linarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 X2)])
  have E4 : Under V (a - u • b) ((z + (x + z) * d) • a + (x - (x + z) * d) • b + x • c) := by
    have X1 : 0 < x - (x + z) * d + (z + (x + z) * d) * u := by linarith
    have X2 : x - (x + z) * d + (z + (x + z) * d) * u < x + z * u := by linarith
    exact under_quad hdet m0 ma mb mc mD hA hx0 hAB X1 hx0 (by linarith [mul_pos hx0 (sub_pos.2 X2)]) (by linarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 X2)])
  have E5 : Under V (a - u • b) ((x + 2 * x * d) • a + (x - 2 * x * d) • b + z • c) := by
    have X1 : 0 < x - 2 * x * d + (x + 2 * x * d) * u := by linarith
    have X2 : x - 2 * x * d + (x + 2 * x * d) * u < x + x * u := by linarith
    refine under_quad hdet m0 ma mb mc mD hA hx0 hAB X1 hz ?_ ?_
    · have t1 := mul_pos hx0 (sub_pos.2 X2)
      have t2 := mul_pos (sub_pos.2 hzx) (sub_pos.2 u2)
      linarith only [t1, t2]
    · have t1 := mul_pos (sub_pos.2 hx1) (sub_pos.2 X2)
      have t2 : 0 < x + u * (x + z - 1) := by
        linarith [mul_pos (sub_pos.2 u3) hx0, mul_pos u0 (show 0 < 2 * x + z - 1 by linarith only [hx, hz])]
      have t3 := mul_pos (sub_pos.2 hzx) t2
      linarith only [t1, t3]
  filter_upwards [E1, E2, E3.eventually ht tendsto_const_nhds, E4.eventually ht tendsto_const_nhds, E5.eventually ht tendsto_const_nhds] with v e1 e2 e3 e4 e5
  exact ⟨e1, e2, e3, e4, e5⟩

/-- **The reflection that fixes `0` and `c`.** If `a - b` is perpendicular to `c`, and `b` is longer than `a`, but not much, then the solid is Rupert. -/
theorem isRupert_of_longer (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hab : ‖a‖ < ‖b‖) {x z : ℝ} (hx : 1 / 2 < x) (hz : 0 < z) (hzx : z < x)
    (hd : (2 * x + z - 1) * (‖b‖ ^ 2 - ‖a‖ ^ 2) < (1 - x) * ‖b - a‖ ^ 2) :
    IsRupert {0, a, b, c, z • a + x • b + x • c, x • a + z • b + x • c, x • a + x • b + z • c} := by
  classical
  have hne : b - a ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hab; exact lt_irrefl _ hab
  have hn : 0 < ‖b - a‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  obtain ⟨d, hdd⟩ : ∃ d, d = (‖b‖ ^ 2 - ‖a‖ ^ 2) / ‖b - a‖ ^ 2 := ⟨_, rfl⟩
  have hdn : d * ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by rw [hdd]; exact div_mul_cancel₀ _ hn.ne'
  have hd0 : 0 < d := by
    rw [hdd]; refine div_pos ?_ hn
    nlinarith only [hab, norm_nonneg a]
  have hd1 : d * (2 * x + z - 1) < 1 - x := by
    refine lt_of_mul_lt_mul_right ?_ hn.le
    calc d * (2 * x + z - 1) * ‖b - a‖ ^ 2 = (2 * x + z - 1) * (d * ‖b - a‖ ^ 2) := by ring
      _ < _ := by rw [hdn]; exact hd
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
  obtain ⟨u, u0, u3, w1, u2⟩ := exists_direction hx hz hd0 hd1
  set V : Finset ℝ³ := {0, a, b, c, z • a + x • b + x • c, x • a + z • b + x • c, x • a + x • b + z • c} with hV
  have m0 : (0 : ℝ³) ∈ V := by simp [hV]
  have ma : a ∈ V := by simp [hV]
  have mb : b ∈ V := by simp [hV]
  have mc : c ∈ V := by simp [hV]
  have mD : z • a + x • b + x • c ∈ V := by simp [hV]
  obtain ⟨v, e1, e2, e3, e4, e5⟩ := (under_copy hdet m0 ma mb mc mD hx hz hzx hd0 u0 u3 w1 u2).exists
  refine isRupert_of_any_segment (w := a - u • b + v • -c) g.isometry (p := 0) (q := c) (interior_nonempty m0 ma mb mc (by simpa using hdet))
    (subset_convexHull ℝ _ m0) (subset_convexHull ℝ _ mc) fun y hy => ?_
  · simp only [hV, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by rw [map_zero]; exact left_mem_segment ℝ _ _)
    · exact .inr (by rw [ga]; exact e1)
    · exact .inr (by rw [gb]; exact e2)
    · exact .inl (by rw [gc]; exact right_mem_segment ℝ _ _)
    · refine .inr ?_
      convert e3 using 1
      simp only [map_add, map_smul, ga, gb, gc]; module
    · refine .inr ?_
      convert e4 using 1
      simp only [map_add, map_smul, ga, gb, gc]; module
    · refine .inr ?_
      convert e5 using 1
      simp only [map_add, map_smul, ga, gb, gc]; module

end Reflection

/-! ## Together -/

section Together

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

/-- The hypothesis on the lengths, for one pair. -/
def Close (x z : ℝ) (a b : ℝ³) : Prop := (2 * x + z - 1) * |‖a‖ ^ 2 - ‖b‖ ^ 2| < (1 - x) * ‖a - b‖ ^ 2

theorem Close.symm (h : Close x z a b) : Close x z b a := by
  unfold Close at *; rwa [abs_sub_comm, norm_sub_rev]

theorem Close.lt_one (h : Close x z a b) (h1 : 1 < x + z) (hzx : z < x) : x < 1 := by
  unfold Close at h
  have := mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith only [h1, hzx]) (abs_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2))
  by_contra hx
  linarith only [h, this, mul_nonneg (sub_nonneg.2 (not_lt.1 hx)) (sq_nonneg ‖a - b‖)]

/-- The angle at `a` in the triangle `0`, `a`, `b` is acute. -/
theorem Close.inner_pos (h : Close x z a b) (h1 : 1 < x + z) (hzx : z < x) : 0 < ⟪a, a - b⟫ := by
  have hx := h.lt_one h1 hzx
  unfold Close at h
  have h2 := mul_le_mul_of_nonneg_right (show 1 - x ≤ 2 * x + z - 1 by linarith) (abs_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2))
  have h3 := lt_of_mul_lt_mul_left (h2.trans_lt h) (by linarith)
  have h4 := neg_abs_le (‖a‖ ^ 2 - ‖b‖ ^ 2)
  rw [norm_sub_sq_real] at h3
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

theorem perp_aux (hdet : Minimality.det3 a b c ≠ 0) (hz : 0 < z) (hzx : z < x) (h1 : 1 < x + z) (h : Close x z a b) (hC : ⟪c, a - b⟫ < 0) :
    IsLocallyRupert (solid a b c x z) := by
  have hA := h.inner_pos h1 hzx
  have hB := h.symm.inner_pos h1 hzx
  have hB' : ⟪b, a - b⟫ = -⟪b, b - a⟫ := by rw [← inner_neg_right, neg_sub]
  have := isLocallyRupert_of_chords hdet (h₀ := x) (h₁ := x) (h₂ := x) (m := x - z) (by linarith) (by linarith) (by linarith) hA hC (by
    rw [hB']
    linarith only [mul_pos (sub_pos.2 (h.lt_one h1 hzx)) hA, mul_pos (show 0 < x by linarith) hB, mul_pos hz (neg_pos.2 hC)])
  rwa [sub_sub_cancel] at this

theorem perp (hdet : Minimality.det3 a b c ≠ 0) (hz : 0 < z) (hzx : z < x) (h1 : 1 < x + z) (h : Close x z a b)
    (hN : ¬ IsLocallyRupert (solid a b c x z)) : ⟪a, c⟫ = ⟪b, c⟫ := by
  have e : ⟪c, a - b⟫ = ⟪a, c⟫ - ⟪b, c⟫ := by rw [inner_sub_right, real_inner_comm a c, real_inner_comm b c]
  rcases lt_trichotomy ⟪c, a - b⟫ 0 with hC | hC | hC
  · exact absurd (perp_aux hdet hz hzx h1 h hC) hN
  · linarith only [e, hC]
  · refine absurd ?_ hN
    rw [← solid_swap]
    refine perp_aux (fun h0 => hdet ?_) hz hzx h1 h.symm (by rw [← neg_sub, inner_neg_right]; linarith)
    simp only [Minimality.det3_expand] at h0 ⊢; linarith

theorem equal_length (hdet : det3 a b c ≠ 0) (hz : 0 < z) (hzx : z < x) (hx : 1 / 2 < x) (h : Close x z a b) (hc : ⟪a, c⟫ = ⟪b, c⟫)
    (hN : ¬ IsRupert (solid a b c x z)) : ‖a‖ = ‖b‖ := by
  have hx0 : 0 < 2 * x + z - 1 := by linarith only [hz, hx]
  rcases lt_trichotomy ‖a‖ ‖b‖ with hC | hC | hC
  · refine absurd (isRupert_of_longer hdet hc hC hx hz hzx ?_) hN
    have h := h.symm
    unfold Close at h
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans_lt h
  · exact hC
  · refine absurd ?_ hN
    rw [← solid_swap]
    refine isRupert_of_longer (fun h0 => hdet ?_) hc.symm hC hx hz hzx ?_
    · simp only [det3] at h0 ⊢; linarith only [h0]
    · unfold Close at h
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans_lt h

/-- **Rupert or symmetric.** -/
theorem symmetric_of_not_isRupert (hli : LinearIndependent ℝ ![a, b, c]) (hz : 0 < z) (hzx : z < x) (h1 : 1 < x + z)
    (hab : Close x z a b) (hbc : Close x z b c) (hca : Close x z c a) (hN : ¬ IsRupert (solid a b c x z)) :
    (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  have hx : 1 / 2 < x := by linarith
  have rot : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → det3 b c a ≠ 0 := fun h h0 => h (by simp only [det3] at h0 ⊢; linarith only [h0])
  have key : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → Close x z a b → ¬ IsRupert (solid a b c x z) → ⟪a, c⟫ = ⟪b, c⟫ ∧ ‖a‖ = ‖b‖ := by
    intro a b c hd h hN
    have hd' : Minimality.det3 a b c ≠ 0 := fun h0 => hd (by simp only [Minimality.det3_expand] at h0; simp only [det3]; linarith only [h0])
    have hp := perp hd' hz hzx h1 h fun hL => hN hL.isRupert
    exact ⟨hp, equal_length hd hz hzx hx h hp hN⟩
  have hd := det3_ne_zero hli
  have k1 := key hd hab hN
  have k2 := key (rot hd) hbc (by rwa [solid_rotate])
  have k3 := key (rot (rot hd)) hca (by rwa [solid_rotate, solid_rotate])
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm a c
  have s3 := real_inner_comm b c
  exact ⟨⟨k1.2, k2.2⟩, by linarith only [s1, s2, k1.1, k2.1], k1.1.symm⟩

end Together

end MinimalityExtra.AffineFamily

end
