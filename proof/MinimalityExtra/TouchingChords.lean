module

public import MinimalityExtra
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.CommonDepth

/-!
# Two parallel faces: chords that touch the plane between them

Proofs of `TouchingChordsWithHiddenVerticesIsLocallyRupert` and its special case `TouchingChordsIsLocallyRupert`. The view is `u' = u - (ζ N) e`, for a small `ζ > 0`, and it is tilted much less. Here `e = cross n u` points to the right, and
`N = 1 / ⟪n, n⟫`. The criterion `CommonDepth.hasInwardMotion_of_support` is applied with the speed `S = lam / ζ + μ (y - o) ± δ`. Here `y` is the depth, `lam = y - μ x - ν`
is the distance from the line between the chords, and `o` is the depth of the axis.

- `near_off`, `near_tie` and `near_strict` are the inequalities at one vertex `(X, Y)` of a chain. The number `τ` is `ζ` times the slope of a line that supports the
  chain in the new view. The depth `Y` is measured from `o`. The right end point of the chord is at `(X + a, P)`, and the left one at `(X - b, -R)`.
- `face_tie` and `face_strict` collect them for one face.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality
open Minimality.CommonDepth (Hidden hidden_empty)

namespace MinimalityExtra.TouchingChords

theorem ev_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) : ∀ᶠ ζ : ℝ in 𝓝[>] 0, f ζ < g ζ :=
  (hf.continuousAt.eventually_lt hg.continuousAt h).filter_mono nhdsWithin_le_nhds

/-- The chain is below the chord, and so also below the line. -/
theorem lam_nonpos {Y a b P R lam μ A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (h1 : P ≤ Y - lam + μ * a) (h2 : -R ≤ Y - lam - μ * b)
    (hB : 0 < B) (c1 : A * a ≤ B * (P - Y)) (c2 : B * (Y + R) ≤ A * b) : lam ≤ 0 := by
  have k1 := mul_le_mul_of_nonneg_right c1 hb
  have k2 := mul_le_mul_of_nonneg_right c2 ha
  have k3 : (Y + R) * a ≤ (P - Y) * b := le_of_mul_le_mul_left (by linarith) hB
  have k4 := mul_le_mul_of_nonneg_right h1 hb
  have k5 := mul_le_mul_of_nonneg_right h2 ha
  have : lam * (a + b) ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_left this hab

/-- A vertex that is not on the line, or that is seen only on the steep edge over the right end. -/
theorem near_off {X Y a b P R lam μ φ N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hP : 0 < P) (hR : 0 < R) (hN : 0 ≤ N)
    (h1 : P ≤ Y - lam + μ * a) (h2 : -R ≤ Y - lam - μ * b) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ τ : ℝ, (τ + ζ ^ 2 * N) * a ≤ ζ * (1 - τ) * (P - Y) → ζ * (1 - τ) * (Y + R) ≤ (τ + ζ ^ 2 * N) * b →
      (lam = 0 → 1 ≤ τ) → lam + ζ * (μ * Y + φ) < τ * (Y - ζ * N * X) := by
  have e0 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, a = 0 → lam + ζ * (μ * Y + φ) < Y - ζ * N * X := by
    by_cases h : a = 0
    · subst h
      exact (ev_lt (by fun_prop) (by fun_prop) (by simp only [zero_mul, add_zero, sub_zero]; linarith)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have e1 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, a ≠ 0 → ζ * (Y - P) < a := by
    by_cases h : a = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_lt (by fun_prop) (by fun_prop) (by simp only [zero_mul]; exact lt_of_le_of_ne ha (Ne.symm h))).mono fun _ h _ => h
  have e2 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < Y → 0 < Y - ζ * N * X := by
    by_cases h : 0 < Y
    · exact (ev_lt (f := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => absurd h' h
  -- the part with `τ ≥ 1`
  have big : ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ τ : ℝ, 1 ≤ τ → (τ + ζ ^ 2 * N) * a ≤ ζ * (1 - τ) * (P - Y) →
      lam + ζ * (μ * Y + φ) < τ * (Y - ζ * N * X) := by
    filter_upwards [e0, e1, e2, self_mem_nhdsWithin] with ζ k0 k1 k2 hζ τ hτ c1
    have hζ : 0 < ζ := hζ
    have hτ' : 0 ≤ τ - 1 := sub_nonneg.2 hτ
    by_cases h : a = 0
    · have k := k0 h
      rcases hτ.eq_or_lt with e | e
      · rw [← e, one_mul]; exact k
      · rw [h, mul_zero] at c1
        have h3 : 0 ≤ ζ * (τ - 1) * (Y - P) := by linarith only [c1]
        have h4 : 0 ≤ Y - P := nonneg_of_mul_nonneg_right h3 (mul_pos hζ (by linarith))
        have h5 := mul_nonneg hτ' (k2 (by linarith)).le
        linarith
    · exfalso
      have k := k1 h
      have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
      have h3 : 0 ≤ ζ ^ 2 * N * a := by positivity
      have h4 := mul_le_mul_of_nonneg_left k.le hτ'
      linarith
  rcases lt_trichotomy lam 0 with hl | hl | hl
  · -- strictly below the line
    rcases le_or_gt 0 Y with hY | hY
    · have k1 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, lam + ζ * (μ * Y + φ) < -(ζ ^ 2 * N) * (Y - ζ * N * X) := ev_lt (by fun_prop) (by fun_prop) (by simpa using hl)
      have k2 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, lam + ζ * (μ * Y + φ) < Y - ζ * N * X := ev_lt (by fun_prop) (by fun_prop) (by simp; linarith)
      filter_upwards [big, k1, k2, self_mem_nhdsWithin] with ζ k0 k1 k2 hζ τ c1 c2 _
      have hζ : 0 < ζ := hζ
      rcases le_or_gt 1 τ with hτ | hτ
      · exact k0 τ hτ c1
      have hA : 0 < τ + ζ ^ 2 * N := by
        have : 0 < ζ * (1 - τ) * (Y + R) := mul_pos (mul_pos hζ (by linarith)) (by linarith)
        exact pos_of_mul_pos_left (this.trans_le c2) hb
      rcases le_or_gt 0 (Y - ζ * N * X) with hZ | hZ
      · linarith [mul_nonneg hA.le hZ]
      · linarith [mul_pos_of_neg_of_neg (sub_neg.2 hτ) hZ]
    · have k1 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, Y - ζ * N * X < 0 := ev_lt (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using hY)
      have k2 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, lam + ζ * (μ * Y + φ) < 0 := ev_lt (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using hl)
      have k3 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, lam + ζ * (μ * Y + φ) < ζ * ((P - Y) / a) * (Y - ζ * N * X) :=
        ev_lt (by fun_prop) (by fun_prop) (by simpa using hl)
      filter_upwards [big, e0, k1, k2, k3, self_mem_nhdsWithin] with ζ k0 e0 k1 k2 k3 hζ τ c1 c2 _
      have hζ : 0 < ζ := hζ
      rcases le_or_gt 1 τ with hτ | hτ
      · exact k0 τ hτ c1
      rcases le_or_gt τ 0 with h0 | h0
      · linarith only [k2, mul_nonneg_of_nonpos_of_nonpos h0 k1.le]
      by_cases h : a = 0
      · linarith only [e0 h, mul_pos_of_neg_of_neg (sub_neg.2 hτ) k1]
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
        have h3 : 0 ≤ ζ ^ 2 * N * a := by positivity
        have h4 : 0 ≤ ζ * τ * (P - Y) := (mul_pos (mul_pos hζ h0) (by linarith only [hP, hY])).le
        have h5 : τ ≤ ζ * ((P - Y) / a) := by
          rw [← mul_div_assoc, le_div_iff₀ ha']; linarith
        exact k3.trans_le (mul_le_mul_of_nonpos_right h5 k1.le)
  · filter_upwards [big] with ζ k0 τ c1 _ h
    exact k0 τ (h hl) c1
  · filter_upwards [big, self_mem_nhdsWithin] with ζ k0 hζ τ c1 c2 _
    rcases le_or_gt 1 τ with hτ | hτ
    · exact k0 τ hτ c1
    · exact absurd (lam_nonpos ha hb hab h1 h2 (mul_pos hζ (sub_pos.2 hτ)) c1 c2) (not_le.2 hl)

/-- The inequality on the line, if the slope is `ρ`. -/
theorem key {X Y μ φ ρ N : ℝ} (h : μ * Y + φ < ρ * Y) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ τ : ℝ, (0 < Y ∧ ζ * (1 - τ) * ρ ≤ τ + ζ ^ 2 * N) ∨ (Y < 0 ∧ τ + ζ ^ 2 * N ≤ ζ * (1 - τ) * ρ) ∨
      τ + ζ ^ 2 * N = ζ * (1 - τ) * ρ → ζ * (μ * Y + φ) < τ * (Y - ζ * N * X) := by
  have k1 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < 1 + ζ * ρ := ev_lt (f := fun _ => 0) (by fun_prop) (by fun_prop) (by simp)
  have k2 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, (μ * Y + φ) * (1 + ζ * ρ) < (ρ - ζ * N) * (Y - ζ * N * X) := ev_lt (by fun_prop) (by fun_prop) (by simpa using h)
  have k3 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < Y → 0 < Y - ζ * N * X := by
    by_cases h : 0 < Y
    · exact (ev_lt (f := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have k4 : ∀ᶠ ζ : ℝ in 𝓝[>] 0, Y < 0 → Y - ζ * N * X < 0 := by
    by_cases h : Y < 0
    · exact (ev_lt (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [k1, k2, k3, k4, self_mem_nhdsWithin] with ζ k1 k2 k3 k4 hζ τ H
  have hζ : 0 < ζ := hζ
  have m1 := mul_lt_mul_of_pos_left k2 hζ
  have m2 : ζ * (ρ - ζ * N) * (Y - ζ * N * X) ≤ τ * (1 + ζ * ρ) * (Y - ζ * N * X) := by
    rcases H with ⟨hY, H⟩ | ⟨hY, H⟩ | H
    · exact mul_le_mul_of_nonneg_right (by linarith only [H]) (k3 hY).le
    · exact mul_le_mul_of_nonpos_right (by linarith) (k4 hY).le
    · exact (congrArg (· * (Y - ζ * N * X)) (show ζ * (ρ - ζ * N) = τ * (1 + ζ * ρ) by linarith)).le
  refine lt_of_mul_lt_mul_right (a := 1 + ζ * ρ) ?_ k1.le
  linarith

/-- A vertex on the line. The term `φ < 0` helps. -/
theorem near_tie {X Y a b P R μ φ N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P) (hR : 0 < R)
    (h1 : P ≤ Y + μ * a) (h2 : -R ≤ Y - μ * b) (hφ : φ < 0) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ τ : ℝ, (τ + ζ ^ 2 * N) * a ≤ ζ * (1 - τ) * (P - Y) → ζ * (1 - τ) * (Y + R) ≤ (τ + ζ ^ 2 * N) * b →
      τ < 1 → ζ * (μ * Y + φ) < τ * (Y - ζ * N * X) := by
  filter_upwards [key (X := X) (Y := Y) (μ := μ) (φ := φ) (ρ := μ) (N := N) (by linarith), self_mem_nhdsWithin] with ζ k hζ τ c1 c2 hτ
  have hB : 0 < ζ * (1 - τ) := mul_pos hζ (sub_pos.2 hτ)
  have m1 := mul_le_mul_of_nonneg_left (show P - Y ≤ μ * a by linarith) hB.le
  have m2 := mul_le_mul_of_nonneg_left (show μ * b ≤ Y + R by linarith only [h2]) hB.le
  refine k τ ?_
  rcases ha.eq_or_lt with h | h
  · refine Or.inl ⟨by rw [← h] at h1; linarith only [hP, h1], ?_⟩
    rcases hb.eq_or_lt with h' | h'
    · rw [← h'] at c2
      rw [← h] at h1
      linarith only [c2, mul_pos hB (show 0 < Y + R by linarith only [hP, hR, h1])]
    · exact le_of_mul_le_mul_right (by linarith) h'
  rcases hb.eq_or_lt with h' | h'
  · refine Or.inr (Or.inl ⟨?_, le_of_mul_le_mul_right (by linarith) h⟩)
    by_contra! hY
    rw [← h'] at c2
    linarith [mul_pos hB (show 0 < Y + R by linarith only [hR, hY])]
  · exact Or.inr (Or.inr (le_antisymm (le_of_mul_le_mul_right (by linarith) h) (le_of_mul_le_mul_right (by linarith) h')))

/-- A vertex on the line, when another point `(X + f, W)` of the face is strictly below the line. Then a small `φ > 0` is possible. -/
theorem near_strict {X Y a b P R μ N f W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P) (hR : 0 < R)
    (h1 : P ≤ Y + μ * a) (h2 : -R ≤ Y - μ * b) (hf : -b ≤ f) (hf' : f ≤ a) (hW : W < Y + μ * f) :
    ∀ᶠ φ : ℝ in 𝓝[>] 0, ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ τ : ℝ, (τ + ζ ^ 2 * N) * a ≤ ζ * (1 - τ) * (P - Y) →
      ζ * (1 - τ) * (Y + R) ≤ (τ + ζ ^ 2 * N) * b → (τ + ζ ^ 2 * N) * f ≤ ζ * (1 - τ) * (W - Y) →
      τ < 1 → ζ * (μ * Y + φ) < τ * (Y - ζ * N * X) := by
  have ne : ∀ ζ τ : ℝ, 0 < ζ * (1 - τ) → (τ + ζ ^ 2 * N) * f ≤ ζ * (1 - τ) * (W - Y) → f ≠ 0 := by
    intro ζ τ hB c3 h
    rw [h] at c3 hW
    linarith only [c3, mul_pos hB (show 0 < Y - W by linarith only [hW])]
  rcases ha.eq_or_lt with h | h
  · -- the right end
    have hY : 0 < Y := by rw [← h] at h1; linarith
    rcases eq_or_ne f 0 with f0 | f0
    · refine Eventually.of_forall fun φ => ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ τ _ _ c3 hτ
      exact absurd f0 (ne ζ τ (mul_pos hζ (sub_pos.2 hτ)) c3)
    have f1 : f < 0 := lt_of_le_of_ne (by linarith) f0
    have hρ : μ < (W - Y) / f := by rw [lt_div_iff_of_neg f1]; linarith
    filter_upwards [ev_lt (f := fun φ => μ * Y + φ) (g := fun _ => (W - Y) / f * Y) (by fun_prop) (by fun_prop)
      (by simpa using mul_lt_mul_of_pos_right hρ hY)] with φ hφ
    filter_upwards [key (X := X) (N := N) hφ] with ζ k τ _ _ c3 _
    refine k τ (Or.inl ⟨hY, ?_⟩)
    rw [← mul_div_assoc, div_le_iff_of_neg f1]
    exact c3
  rcases hb.eq_or_lt with h' | h'
  · -- the left end
    by_cases hY : 0 ≤ Y
    · refine Eventually.of_forall fun φ => ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ τ _ c2 _ hτ
      rw [← h'] at c2
      linarith [mul_pos (mul_pos hζ (sub_pos.2 hτ)) (show 0 < Y + R by linarith only [hR, hY])]
    have hY : Y < 0 := not_le.1 hY
    rcases eq_or_ne f 0 with f0 | f0
    · refine Eventually.of_forall fun φ => ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ τ _ _ c3 hτ
      exact absurd f0 (ne ζ τ (mul_pos hζ (sub_pos.2 hτ)) c3)
    have f1 : 0 < f := lt_of_le_of_ne (by linarith) (Ne.symm f0)
    have hρ : (W - Y) / f < μ := by rw [div_lt_iff₀ f1]; linarith
    filter_upwards [ev_lt (f := fun φ => μ * Y + φ) (g := fun _ => (W - Y) / f * Y) (by fun_prop) (by fun_prop)
      (by simpa using mul_lt_mul_of_neg_right hρ hY)] with φ hφ
    filter_upwards [key (X := X) (N := N) hφ] with ζ k τ _ _ c3 _
    refine k τ (Or.inr (Or.inl ⟨hY, ?_⟩))
    rw [← mul_div_assoc, le_div_iff₀ f1]
    exact c3
  · -- between the ends there is no such line
    refine Eventually.of_forall fun φ => ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ τ c1 c2 c3 hτ
    exfalso
    have hB : 0 < ζ * (1 - τ) := mul_pos hζ (sub_pos.2 hτ)
    have m1 := mul_le_mul_of_nonneg_left (show P - Y ≤ μ * a by linarith) hB.le
    have m2 := mul_le_mul_of_nonneg_left (show μ * b ≤ Y + R by linarith) hB.le
    have e : τ + ζ ^ 2 * N = ζ * (1 - τ) * μ :=
      le_antisymm (le_of_mul_le_mul_right (by linarith) h) (le_of_mul_le_mul_right (by linarith) h')
    rw [e] at c3
    linarith [mul_pos hB (show 0 < Y + μ * f - W by linarith only [hW])]

/-! ### One face -/

/-- The speed upward: a large multiple of the distance from the line, a term that compensates the turn along the line, and a constant. -/
noncomputable def speed (e u : ℝ³) (μ ν o φ ζ : ℝ) (v : ℝ³) : ℝ := (⟪u, v⟫ - μ * ⟪e, v⟫ - ν) / ζ + (μ * (⟪u, v⟫ - o) + φ)

theorem support {F : Finset ℝ³} {e u v P : ℝ³} {ζ N t : ℝ} (hζ : 0 < ζ) (hP : P ∈ convexHull ℝ (F : Set ℝ³))
    (h : ∀ w ∈ F, t * ⟪e + ζ • u, w⟫ - ⟪u - (ζ * N) • e, w⟫ ≤ t * ⟪e + ζ • u, v⟫ - ⟪u - (ζ * N) • e, v⟫) :
    (t * ζ + ζ ^ 2 * N) * (⟪e, P⟫ - ⟪e, v⟫) ≤ ζ * (1 - t * ζ) * (⟪u, P⟫ - ⟪u, v⟫) := by
  have h1 := CommonDepth.le_of_mem_hull (m := t • (e + ζ • u) - (u - (ζ * N) • e)) (fun w hw => by
    rw [inner_sub_left, real_inner_smul_left]; exact h w hw) hP
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h1
  have := mul_le_mul_of_nonneg_left h1 hζ.le
  linarith

theorem speed_lt {e u v : ℝ³} {μ ν o φ ζ N t : ℝ} (hζ : 0 < ζ)
    (h : (⟪u, v⟫ - μ * ⟪e, v⟫ - ν) + ζ * (μ * (⟪u, v⟫ - o) + φ) < t * ζ * (⟪u, v⟫ - o - ζ * N * ⟪e, v⟫)) :
    speed e u μ ν o φ ζ v < t * (⟪u - (ζ * N) • e, v⟫ - o) := by
  rw [inner_sub_left, real_inner_smul_left, speed]
  refine lt_of_mul_lt_mul_left (a := ζ) ?_ hζ.le
  rw [mul_add, mul_div_cancel₀ _ hζ.ne']
  linarith

theorem face_tie {F : Finset ℝ³} {e u p q : ℝ³} {μ ν o φ N : ℝ} (hN : 0 ≤ N) (hp : p ∈ convexHull ℝ (F : Set ℝ³))
    (hq : q ∈ convexHull ℝ (F : Set ℝ³)) (hqp : ⟪e, q⟫ < ⟪e, p⟫) (bF : ∀ x ∈ F, ⟪e, q⟫ ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ ⟪e, p⟫) (tp : o < ⟪u, p⟫) (tq : ⟪u, q⟫ < o)
    (lp : ⟪u, p⟫ ≤ μ * ⟪e, p⟫ + ν) (lq : ⟪u, q⟫ ≤ μ * ⟪e, q⟫ + ν) (hφ : φ < 0) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ,
      (∀ w ∈ F, t * ⟪e + ζ • u, w⟫ - ⟪u - (ζ * N) • e, w⟫ ≤ t * ⟪e + ζ • u, v⟫ - ⟪u - (ζ * N) • e, v⟫) →
      speed e u μ ν o φ ζ v < t * (⟪u - (ζ * N) • e, v⟫ - o) := by
  refine (eventually_all_finset F).2 fun v hv => ?_
  have b := bF v hv
  have k1 := near_off (X := ⟪e, v⟫) (Y := ⟪u, v⟫ - o) (a := ⟪e, p⟫ - ⟪e, v⟫) (b := ⟪e, v⟫ - ⟪e, q⟫) (P := ⟪u, p⟫ - o) (R := o - ⟪u, q⟫)
    (lam := ⟪u, v⟫ - μ * ⟪e, v⟫ - ν) (μ := μ) (φ := φ) (N := N) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hN
    (by linarith) (by linarith)
  have k2 : ⟪u, v⟫ - μ * ⟪e, v⟫ - ν = 0 → _ := fun h0 =>
    near_tie (X := ⟪e, v⟫) (Y := ⟪u, v⟫ - o) (a := ⟪e, p⟫ - ⟪e, v⟫) (b := ⟪e, v⟫ - ⟪e, q⟫) (P := ⟪u, p⟫ - o) (R := o - ⟪u, q⟫)
      (μ := μ) (φ := φ) (N := N) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hφ
  filter_upwards [k1, eventually_imp_distrib_left.2 k2, self_mem_nhdsWithin] with ζ k1 k2 hζ t ht
  have hζ : 0 < ζ := hζ
  have c1 := support hζ hp ht
  have c2 := support hζ hq ht
  refine speed_lt hζ ?_
  by_cases h : ⟪u, v⟫ - μ * ⟪e, v⟫ - ν = 0 ∧ t * ζ < 1
  · have := k2 h.1 (t * ζ) (by linarith) (by linarith) h.2
    linarith [h.1]
  · exact k1 (t * ζ) (by linarith) (by linarith) fun h0 => not_lt.1 fun h1 => h ⟨h0, h1⟩

theorem face_strict {F : Finset ℝ³} {e u p q w : ℝ³} {μ ν o N : ℝ} (hN : 0 ≤ N) (hp : p ∈ convexHull ℝ (F : Set ℝ³))
    (hq : q ∈ convexHull ℝ (F : Set ℝ³)) (hqp : ⟪e, q⟫ < ⟪e, p⟫) (bF : ∀ x ∈ F, ⟪e, q⟫ ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ ⟪e, p⟫) (tp : o < ⟪u, p⟫) (tq : ⟪u, q⟫ < o)
    (lp : ⟪u, p⟫ ≤ μ * ⟪e, p⟫ + ν) (lq : ⟪u, q⟫ ≤ μ * ⟪e, q⟫ + ν) (hw : w ∈ F) (lw : ⟪u, w⟫ < μ * ⟪e, w⟫ + ν) :
    ∀ᶠ φ : ℝ in 𝓝[>] 0, ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ,
      (∀ w ∈ F, t * ⟪e + ζ • u, w⟫ - ⟪u - (ζ * N) • e, w⟫ ≤ t * ⟪e + ζ • u, v⟫ - ⟪u - (ζ * N) • e, v⟫) →
      speed e u μ ν o φ ζ v < t * (⟪u - (ζ * N) • e, v⟫ - o) := by
  have bw := bF w hw
  have H : ∀ v ∈ F, ∀ᶠ φ : ℝ in 𝓝[>] 0, ⟪u, v⟫ - μ * ⟪e, v⟫ - ν = 0 → _ := fun v hv => eventually_imp_distrib_left.2 fun h0 =>
    near_strict (X := ⟪e, v⟫) (Y := ⟪u, v⟫ - o) (a := ⟪e, p⟫ - ⟪e, v⟫) (b := ⟪e, v⟫ - ⟪e, q⟫) (P := ⟪u, p⟫ - o) (R := o - ⟪u, q⟫)
      (μ := μ) (N := N) (f := ⟪e, w⟫ - ⟪e, v⟫) (W := ⟪u, w⟫ - o) (by linarith [bF v hv]) (by linarith [bF v hv]) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  filter_upwards [(eventually_all_finset F).2 H] with φ H
  refine (eventually_all_finset F).2 fun v hv => ?_
  have b := bF v hv
  have k1 := near_off (X := ⟪e, v⟫) (Y := ⟪u, v⟫ - o) (a := ⟪e, p⟫ - ⟪e, v⟫) (b := ⟪e, v⟫ - ⟪e, q⟫) (P := ⟪u, p⟫ - o) (R := o - ⟪u, q⟫)
    (lam := ⟪u, v⟫ - μ * ⟪e, v⟫ - ν) (μ := μ) (φ := φ) (N := N) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hN
    (by linarith) (by linarith)
  filter_upwards [k1, eventually_imp_distrib_left.2 (H v hv), self_mem_nhdsWithin] with ζ k1 k2 hζ t ht
  have hζ : 0 < ζ := hζ
  have c1 := support hζ hp ht
  have c2 := support hζ hq ht
  have c3 := support hζ (subset_convexHull ℝ _ hw) ht
  refine speed_lt hζ ?_
  by_cases h : ⟪u, v⟫ - μ * ⟪e, v⟫ - ν = 0 ∧ t * ζ < 1
  · have := k2 h.1 (t * ζ) (by linarith only [c1]) (by linarith) (by linarith) h.2
    linarith [h.1]
  · exact k1 (t * ζ) (by linarith) (by linarith) fun h0 => not_lt.1 fun h1 => h ⟨h0, h1⟩

/-- In the new view, all vertices over the right end are deeper than `o`. -/
theorem right_end {F : Finset ℝ³} {e u p : ℝ³} {o N : ℝ} (hp : p ∈ convexHull ℝ (F : Set ℝ³)) (bF : ∀ x ∈ F, ⟪e, x⟫ ≤ ⟪e, p⟫) (tp : o < ⟪u, p⟫) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ F, (∀ w ∈ F, ⟪e + ζ • u, w⟫ ≤ ⟪e + ζ • u, v⟫) → o < ⟪u - (ζ * N) • e, v⟫ := by
  refine (eventually_all_finset F).2 fun v hv => ?_
  filter_upwards [ev_lt (f := fun ζ => o + ζ * N * ⟪e, v⟫) (g := fun _ => ⟪u, p⟫) (by fun_prop) (by fun_prop) (by simpa using tp),
    self_mem_nhdsWithin] with ζ h hζ hmax
  have hζ : 0 < ζ := hζ
  have h1 := CommonDepth.le_of_mem_hull hmax hp
  simp only [inner_add_left, real_inner_smul_left] at h1
  have h2 : ⟪u, p⟫ ≤ ⟪u, v⟫ := le_of_mul_le_mul_left (by linarith [bF v hv]) hζ
  rw [inner_sub_left, real_inner_smul_left]
  linarith

theorem left_end {F : Finset ℝ³} {e u q : ℝ³} {o N : ℝ} (hq : q ∈ convexHull ℝ (F : Set ℝ³)) (bF : ∀ x ∈ F, ⟪e, q⟫ ≤ ⟪e, x⟫) (tq : ⟪u, q⟫ < o) :
    ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ F, (∀ w ∈ F, ⟪e + ζ • u, v⟫ ≤ ⟪e + ζ • u, w⟫) → ⟪u - (ζ * N) • e, v⟫ < o := by
  filter_upwards [right_end (e := -e) (u := -u) (o := -o) (N := N) hq (fun x hx => by simpa using bF x hx) (by simpa using tq)] with ζ h v hv hmin
  have e1 : ∀ w, ⟪-e + ζ • -u, w⟫ = -⟪e + ζ • u, w⟫ := fun w => by
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left]; ring
  have e2 : ∀ w, ⟪-u - (ζ * N) • -e, w⟫ = -⟪u - (ζ * N) • e, w⟫ := fun w => by
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left]; ring
  have := h v hv fun w hw => by rw [e1, e1]; exact neg_le_neg (hmin w hw)
  rw [e2] at this
  linarith

/-! ### The motion -/

theorem real_inner_eq (x y : ℝ³) : ⟪x, y⟫ = y 0 * x 0 + y 1 * x 1 + y 2 * x 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]

/-- The faces are at the heights 1 and 0, and the chord of `F` is on the near side of the line. -/
theorem of_near {M F G : Finset ℝ³} {n u p q r s : ℝ³} {o μ ν : ℝ} (hn : n ≠ 0) (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hF1 : ∀ v ∈ F, ⟪n, v⟫ = 1) (hG0 : ∀ v ∈ G, ⟪n, v⟫ = 0)
    (hp : p ∈ convexHull ℝ (F : Set ℝ³)) (hq : q ∈ convexHull ℝ (F : Set ℝ³)) (hr : r ∈ convexHull ℝ (G : Set ℝ³)) (hs : s ∈ convexHull ℝ (G : Set ℝ³))
    (h1 : ⟪Minimality.cross n u, q⟫ < ⟪Minimality.cross n u, p⟫) (h2 : ⟪Minimality.cross n u, s⟫ < ⟪Minimality.cross n u, r⟫)
    (bF : ∀ x ∈ F, ⟪Minimality.cross n u, q⟫ ≤ ⟪Minimality.cross n u, x⟫ ∧ ⟪Minimality.cross n u, x⟫ ≤ ⟪Minimality.cross n u, p⟫)
    (bG : ∀ x ∈ G, ⟪Minimality.cross n u, s⟫ ≤ ⟪Minimality.cross n u, x⟫ ∧ ⟪Minimality.cross n u, x⟫ ≤ ⟪Minimality.cross n u, r⟫)
    (tp : o < ⟪u, p⟫) (tr : o < ⟪u, r⟫) (tq : ⟪u, q⟫ < o) (ts : ⟪u, s⟫ < o)
    (lp : ⟪u, p⟫ ≤ μ * ⟪Minimality.cross n u, p⟫ + ν) (lq : ⟪u, q⟫ ≤ μ * ⟪Minimality.cross n u, q⟫ + ν)
    (lr : μ * ⟪Minimality.cross n u, r⟫ + ν ≤ ⟪u, r⟫) (ls : μ * ⟪Minimality.cross n u, s⟫ + ν ≤ ⟪u, s⟫)
    (hw : (∃ w ∈ F, ⟪u, w⟫ < μ * ⟪Minimality.cross n u, w⟫ + ν) ∨ ∃ w ∈ G, μ * ⟪Minimality.cross n u, w⟫ + ν < ⟪u, w⟫)
    (hH : Hidden (F ∪ G) M u) : HasInwardMotion (F ∪ G ∪ M) := by
  classical
  have neF : F.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨p, hp⟩
  have neG : G.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨r, hr⟩
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  set e := Minimality.cross n u with he
  set N := 1 / ⟪n, n⟫ with hNd
  have hN0 : 0 ≤ N := by positivity
  have hne : ⟪n, e⟫ = 0 := SidePlane.cross_perp_left n u
  have hue : ⟪u, e⟫ = 0 := by
    simp only [he, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Minimality.cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcr : ∀ ζ : ℝ, Minimality.cross n (u - (ζ * N) • e) = e + ζ • u := fun ζ => by
    have h3 : Minimality.cross n e = -(⟪n, n⟫ • u) := by
      have h4 : Minimality.cross n e = ⟪n, u⟫ • n - ⟪n, n⟫ • u := by
        rw [he, real_inner_eq n u, real_inner_eq n n]
        ext i
        fin_cases i <;> simp [Minimality.cross] <;> ring
      rw [h4, hnu, zero_smul, zero_sub]
    have h5 : Minimality.cross n (u - (ζ * N) • e) = Minimality.cross n u - (ζ * N) • Minimality.cross n e := by
      generalize ζ * N = k
      ext i; fin_cases i <;> simp [Minimality.cross] <;> ring
    rw [h5, h3, smul_neg, sub_neg_eq_add, smul_smul, hNd, mul_assoc, one_div, inv_mul_cancel₀ hN.ne', mul_one]
  -- the speed for `F`, and the mirror image for `G`
  obtain ⟨φ, evF, evG⟩ : ∃ φ : ℝ, (∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ,
      (∀ w ∈ F, t * ⟪e + ζ • u, w⟫ - ⟪u - (ζ * N) • e, w⟫ ≤ t * ⟪e + ζ • u, v⟫ - ⟪u - (ζ * N) • e, v⟫) →
      speed e u μ ν o φ ζ v < t * (⟪u - (ζ * N) • e, v⟫ - o)) ∧ ∀ᶠ ζ : ℝ in 𝓝[>] 0, ∀ v ∈ G, ∀ t : ℝ,
      (∀ w ∈ G, t * ⟪-e + ζ • -u, w⟫ - ⟪-u - (ζ * N) • -e, w⟫ ≤ t * ⟪-e + ζ • -u, v⟫ - ⟪-u - (ζ * N) • -e, v⟫) →
      speed (-e) (-u) μ (-ν) (-o) (-φ) ζ v < t * (⟪-u - (ζ * N) • -e, v⟫ - -o) := by
    have a1 : ⟪-e, r⟫ < ⟪-e, s⟫ := by simpa using h2
    have a2 : ∀ x ∈ G, ⟪-e, r⟫ ≤ ⟪-e, x⟫ ∧ ⟪-e, x⟫ ≤ ⟪-e, s⟫ := fun x hx => by simpa using (bG x hx).symm
    have a3 : -o < ⟪-u, s⟫ := by simpa using ts
    have a4 : ⟪-u, r⟫ < -o := by simpa using tr
    have a5 : ⟪-u, s⟫ ≤ μ * ⟪-e, s⟫ + -ν := by simp only [inner_neg_left]; linarith only [ls]
    have a6 : ⟪-u, r⟫ ≤ μ * ⟪-e, r⟫ + -ν := by simp only [inner_neg_left]; linarith only [lr]
    rcases hw with ⟨w, hw, lw⟩ | ⟨w, hw, lw⟩
    · obtain ⟨φ, h, hφ⟩ := ((face_strict hN0 hp hq h1 bF tp tq lp lq hw lw).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      exact ⟨φ, h, face_tie hN0 hs hr a1 a2 a3 a4 a5 a6 (neg_neg_of_pos hφ)⟩
    · obtain ⟨φ, h, hφ⟩ := ((face_strict (N := N) hN0 hs hr a1 a2 a3 a4 a5 a6 hw (by simp only [inner_neg_left]; linarith only [lw])).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      exact ⟨-φ, face_tie hN0 hp hq h1 bF tp tq lp lq (neg_neg_of_pos hφ), by rw [neg_neg]; exact h⟩
  have evH : ∀ᶠ ζ : ℝ in 𝓝[>] 0, Hidden (F ∪ G) M (u - (ζ * N) • e) := by
    have hcont : Continuous fun ζ : ℝ => u - (ζ * N) • e := by fun_prop
    have t := hcont.tendsto 0
    simp only [zero_mul, zero_smul, sub_zero] at t
    exact (t.eventually hH.eventually).filter_mono nhdsWithin_le_nhds
  obtain ⟨ζ, hHζ, ⟨⟨kF, kG⟩, ⟨rF, lF⟩, rG, lG⟩, hζ⟩ := (evH.and (((evF.and evG).and (((right_end (N := N) hp (fun x hx => (bF x hx).2) tp).and
    (left_end (N := N) hq (fun x hx => (bF x hx).1) tq)).and ((right_end (N := N) hr (fun x hx => (bG x hx).2) tr).and
    (left_end (N := N) hs (fun x hx => (bG x hx).1) ts)))).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
  have hζ : 0 < ζ := hζ
  clear evF evG
  set e' := e + ζ • u with he'
  set u' := u - (ζ * N) • e with hu'
  have g1 : ∀ w, ⟪-e + ζ • -u, w⟫ = -⟪e', w⟫ := fun w => by
    simp only [he', inner_add_left, inner_neg_left, real_inner_smul_left]; ring
  have g2 : ∀ w, ⟪-u - (ζ * N) • -e, w⟫ = -⟪u', w⟫ := fun w => by
    simp only [hu', inner_sub_left, inner_neg_left, real_inner_smul_left]; ring
  have g3 : ∀ w, speed (-e) (-u) μ (-ν) (-o) (-φ) ζ w = -speed e u μ ν o φ ζ w := fun w => by
    simp only [speed, inner_neg_left]; ring
  simp only [g1, g2, g3] at kG
  obtain ⟨f₁, hf₁, f₁l⟩ := F.exists_min_image (fun v => ⟪e', v⟫) neF
  obtain ⟨f₂, hf₂, f₂r⟩ := F.exists_max_image (fun v => ⟪e', v⟫) neF
  obtain ⟨g₁, hg₁, g₁l⟩ := G.exists_min_image (fun v => ⟪e', v⟫) neG
  obtain ⟨g₂, hg₂, g₂r⟩ := G.exists_max_image (fun v => ⟪e', v⟫) neG
  have eF : ∀ v ∈ F, ⟪e', f₁⟫ ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ ⟪e', f₂⟫ ∧ (⟪e', v⟫ = ⟪e', f₁⟫ → ⟪u', v⟫ < o) ∧ (⟪e', v⟫ = ⟪e', f₂⟫ → o < ⟪u', v⟫) :=
    fun v hv => ⟨f₁l v hv, f₂r v hv, fun h => lF v hv fun w hw => h.le.trans (f₁l w hw), fun h => rF v hv fun w hw => (f₂r w hw).trans h.ge⟩
  have eG : ∀ v ∈ G, ⟪e', g₁⟫ ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ ⟪e', g₂⟫ ∧ (⟪e', v⟫ = ⟪e', g₁⟫ → ⟪u', v⟫ < o) ∧ (⟪e', v⟫ = ⟪e', g₂⟫ → o < ⟪u', v⟫) :=
    fun v hv => ⟨g₁l v hv, g₂r v hv, fun h => lG v hv fun w hw => h.le.trans (g₁l w hw), fun h => rG v hv fun w hw => (g₂r w hw).trans h.ge⟩
  have mF : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ, (∀ w ∈ F, t * ⟪e', w⟫ - ⟪u', w⟫ ≤ t * ⟪e', v⟫ - ⟪u', v⟫) →
      c * (|t| + 1) ≤ t * (⟪u', v⟫ - o) - speed e u μ ν o φ ζ v :=
    (eventually_all_finset F).2 fun v hv => CommonDepth.margin_vertex (x := fun v => ⟪e', v⟫) (y := fun v => ⟪u', v⟫) hf₁ hf₂
      ⟨(eF v hv).1, (eF v hv).2.1⟩ (eF v hv).2.2.1 (eF v hv).2.2.2 (kF v hv)
  have mG : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ v ∈ G, ∀ t : ℝ, (∀ w ∈ G, t * -⟪e', w⟫ - -⟪u', w⟫ ≤ t * -⟪e', v⟫ - -⟪u', v⟫) →
      c * (|t| + 1) ≤ t * (-⟪u', v⟫ - -o) - -speed e u μ ν o φ ζ v :=
    (eventually_all_finset G).2 fun v hv => CommonDepth.margin_vertex (x := fun v => -⟪e', v⟫) (y := fun v => -⟪u', v⟫) hg₂ hg₁
      ⟨neg_le_neg (eG v hv).2.1, neg_le_neg (eG v hv).1⟩ (fun h => neg_lt_neg ((eG v hv).2.2.2 (neg_injective h)))
      (fun h => neg_lt_neg ((eG v hv).2.2.1 (neg_injective h))) (kG v hv)
  obtain ⟨c, ⟨hcF, hcG⟩, hc⟩ := ((mF.and mG).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have mV : ∀ v ∈ F ∪ G, (v ∈ F ∧ ⟪n, v⟫ = 1) ∨ (v ∈ G ∧ ⟪n, v⟫ = 0) := fun v hv =>
    (mem_union.1 hv).imp (fun h => ⟨h, hF1 v h⟩) fun h => ⟨h, hG0 v h⟩
  have toF : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 1 → v ∈ F := fun v hv h => by
    rcases mV v hv with h' | h'
    · exact h'.1
    · rw [h'.2] at h; norm_num at h
  have toG : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 0 → v ∈ G := fun v hv h => by
    rcases mV v hv with h' | h'
    · rw [h'.2] at h; norm_num at h
    · exact h'.1
  have hcr' : Minimality.cross n u' = e' := hcr ζ
  have sS : ∀ v, ⟪ζ⁻¹ • (u - μ • e) + μ • u, v⟫ + (-(ζ⁻¹ * ν) - μ * o + φ) = speed e u μ ν o φ ζ v := fun v => by
    simp only [speed, inner_add_left, inner_sub_left, real_inner_smul_left, div_eq_inv_mul]; ring
  have hu0 : u' ≠ 0 := by
    intro h
    have h3 : ⟪u, u'⟫ = ⟪u, u⟫ := by rw [hu', inner_sub_right, real_inner_smul_right, hue]; ring
    rw [h, inner_zero_right] at h3
    exact hU.ne h3
  refine CommonDepth.hasInwardMotion_of_support (M := M) (n := n) (u := u') (B := ζ⁻¹ • (u - μ • e) + μ • u) (s₀ := -(ζ⁻¹ * ν) - μ * o + φ) (c := c) (o := o) hn hu0
    (by rw [hu', inner_sub_right, real_inner_smul_right, hnu, hne]; ring) (fun v hv => (mV v hv).symm.imp (fun h => h.2) fun h => h.2)
    ⟨mem_union_left _ hf₁, hF1 _ hf₁⟩ ⟨mem_union_left _ hf₂, hF1 _ hf₂⟩ ⟨mem_union_right _ hg₁, hG0 _ hg₁⟩ ⟨mem_union_right _ hg₂, hG0 _ hg₂⟩
    (fun v hv h => by rw [hcr']; exact eF v (toF v hv h)) (fun v hv h => by rw [hcr']; exact eG v (toG v hv h))
    (by simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hnu, hne]; ring) hc
    (fun v hv h t ht => ?_) (fun v hv h t ht => ?_) hHζ
  · rw [sS]
    rw [hcr'] at ht
    exact hcF v (toF v hv h) t fun w hw => ht w (mem_union_left _ hw) (hF1 w hw)
  · rw [sS]
    rw [hcr'] at ht
    have := hcG v (toG v hv h) (-t) fun w hw => by linarith [ht w (mem_union_right _ hw) (hG0 w hw)]
    rw [abs_neg] at this
    linarith

/-! ### All positions of the faces and of the plane -/

/-- Points `p`, `q` over the ends of `F`, and `r`, `s` over the ends of `G`. The right ones are deeper than `t`, and the left ones are less deep. -/
structure Chords (F G : Finset ℝ³) (n l p q r s : ℝ³) (a b t : ℝ) : Prop where
  hF : ∀ x ∈ F, ⟪n, x⟫ = a
  hG : ∀ x ∈ G, ⟪n, x⟫ = b
  hnl : ⟪n, l⟫ = 0
  h1 : ⟪l, q⟫ < ⟪l, p⟫
  h2 : ⟪l, s⟫ < ⟪l, r⟫
  hp : p ∈ convexHull ℝ (F : Set ℝ³)
  hq : q ∈ convexHull ℝ (F : Set ℝ³)
  hr : r ∈ convexHull ℝ (G : Set ℝ³)
  hs : s ∈ convexHull ℝ (G : Set ℝ³)
  bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫
  bG : ∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫
  tp : t < ⟪cross n l, p⟫
  tr : t < ⟪cross n l, r⟫
  tq : ⟪cross n l, q⟫ < t
  ts : ⟪cross n l, s⟫ < t

theorem cross_neg_right (n l : ℝ³) : cross n (-l) = -cross n l := by ext i; fin_cases i <;> simp [cross] <;> ring

/-- Look from behind. -/
theorem Chords.flip {F G : Finset ℝ³} {n l p q r s : ℝ³} {a b t : ℝ} (h : Chords F G n l p q r s a b t) :
    Chords F G n (-l) q p s r a b (-t) where
  hF := h.hF
  hG := h.hG
  hnl := by rw [inner_neg_right, h.hnl, neg_zero]
  h1 := by simpa using h.h1
  h2 := by simpa using h.h2
  hp := h.hq
  hq := h.hp
  hr := h.hs
  hs := h.hr
  bF x hx := by simpa using (h.bF x hx).symm
  bG x hx := by simpa using (h.bG x hx).symm
  tp := by rw [cross_neg_right, inner_neg_left]; linarith [h.tq]
  tr := by rw [cross_neg_right, inner_neg_left]; linarith [h.ts]
  tq := by rw [cross_neg_right, inner_neg_left]; linarith [h.tp]
  ts := by rw [cross_neg_right, inner_neg_left]; linarith [h.tr]

theorem Chords.swap {F G : Finset ℝ³} {n l p q r s : ℝ³} {a b t : ℝ} (h : Chords F G n l p q r s a b t) :
    Chords G F n l r s p q b a t :=
  ⟨h.hG, h.hF, h.hnl, h.h2, h.h1, h.hr, h.hs, h.hp, h.hq, h.bG, h.bF, h.tr, h.tp, h.ts, h.tq⟩

theorem of_sign {M F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : a < b) (h : Chords F G n l p q r s a b t)
    (hmn : ⟪m, n⟫ = 0) (hmd : ⟪m, cross n l⟫ < 0) (mp : c ≤ ⟪m, p⟫) (mq : c ≤ ⟪m, q⟫) (mr : ⟪m, r⟫ ≤ c) (ms : ⟪m, s⟫ ≤ c)
    (hw : (∃ w ∈ F, c < ⟪m, w⟫) ∨ ∃ w ∈ G, ⟪m, w⟫ < c) (hH : Hidden (F ∪ G) M (cross n l)) :
    IsLocallyRupert (F ∪ G ∪ M) := by
  classical
  obtain ⟨hF, hG, hnl, h1, h2, hp, hq, hr, hs, bF, bG, tp, tr, tq, ts⟩ := h
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := ParallelFaces.inner_eq_of_mem_convexHull hF hp
    have h2 := ParallelFaces.inner_eq_of_mem_convexHull hG hr
    simp only [inner_zero_left] at h1 h2
    linarith only [hab, h1, h2]
  have hl : l ≠ 0 := by rintro rfl; simp at h1
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hL : 0 < ⟪l, l⟫ := real_inner_self_pos.2 hl
  have hk : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  set z : ℝ³ := -((b / ⟪n, n⟫) • n) with hz
  set n' : ℝ³ := -((b - a)⁻¹ • n) with hn'
  have ns : ⟪n, z⟫ = -b := by rw [hz, inner_neg_right, real_inner_smul_right, div_mul_cancel₀ _ hN.ne']
  have ls : ⟪l, z⟫ = 0 := by rw [hz, inner_neg_right, real_inner_smul_right, real_inner_comm n l, hnl]; ring
  have ds : ⟪cross n l, z⟫ = 0 := by
    rw [hz, inner_neg_right, real_inner_smul_right, real_inner_comm n (cross n l), ParallelFaces.inner_left_cross]; ring
  have e1 : ∀ x, ⟪n', z + x⟫ = (b - a)⁻¹ * (b - ⟪n, x⟫) := fun x => by
    rw [hn', inner_neg_left, real_inner_smul_left, inner_add_right, ns]; ring
  have e2 : ∀ x, ⟪Minimality.cross n' (cross n l), z + x⟫ = (b - a)⁻¹ * ⟪n, n⟫ * ⟪l, x⟫ := fun x => by
    have : Minimality.cross n' (cross n l) = ((b - a)⁻¹ * ⟪n, n⟫) • l - ((b - a)⁻¹ * ⟪n, l⟫) • n := by
      rw [hn']
      generalize (b - a)⁻¹ = k
      rw [real_inner_eq n n, real_inner_eq n l]
      ext i
      fin_cases i <;> simp [Minimality.cross, MinimalityExtra.cross] <;> ring
    rw [this, hnl, mul_zero, zero_smul, sub_zero, real_inner_smul_left, inner_add_right, ls, zero_add]
  have e3 : ∀ x, ⟪cross n l, z + x⟫ = ⟪cross n l, x⟫ := fun x => by rw [inner_add_right, ds, zero_add]
  have hkN : 0 < (b - a)⁻¹ * ⟪n, n⟫ := mul_pos hk hN
  -- the plane as a line of the screen from above
  obtain ⟨μ, ν, ρ, hρ, hline⟩ : ∃ μ ν ρ : ℝ, ρ < 0 ∧
      ∀ x, ⟪cross n l, x⟫ - (μ * ((b - a)⁻¹ * ⟪n, n⟫ * ⟪l, x⟫) + ν) = ρ * (⟪m, x⟫ - c) := by
    refine ⟨-(⟪n, n⟫ * ⟪l, m⟫) / (⟪m, cross n l⟫ * ((b - a)⁻¹ * ⟪n, n⟫)), ⟪n, n⟫ * ⟪l, l⟫ * c / ⟪m, cross n l⟫,
      ⟪n, n⟫ * ⟪l, l⟫ / ⟪m, cross n l⟫, div_neg_of_pos_of_neg (mul_pos hN hL) hmd, fun x => ?_⟩
    have fr : ⟪n, n⟫ * ⟪l, l⟫ * ⟪m, x⟫ = ⟪cross n l, m⟫ * ⟪cross n l, x⟫ + ⟪l, l⟫ * (⟪n, m⟫ * ⟪n, x⟫) + ⟪n, n⟫ * (⟪l, m⟫ * ⟪l, x⟫) :=
      SidePlane.frame hnl m x
    rw [real_inner_comm m n, hmn, real_inner_comm m (cross n l)] at fr
    generalize (b - a)⁻¹ * ⟪n, n⟫ = k at hkN ⊢
    have hd := hmd.ne
    have hk' := hkN.ne'
    field_simp
    linarith
  have hull : ∀ {H : Finset ℝ³} {x : ℝ³}, x ∈ convexHull ℝ (H : Set ℝ³) → z + x ∈ convexHull ℝ ((H.image fun x => z + x : Finset ℝ³) : Set ℝ³) := by
    intro H x hx
    have : convexHull ℝ ((H.image fun x => z + x : Finset ℝ³) : Set ℝ³) = (fun x => z + x) '' convexHull ℝ (H : Set ℝ³) := by
      rw [coe_image]
      exact convexHull_vadd (𝕜 := ℝ) z (H : Set ℝ³)
    rw [this]
    exact ⟨x, hx, rfl⟩
  refine isLocallyRupert_of_isLocallyRupert_image_add z _ ?_
  rw [image_union, image_union]
  refine (of_near (M := M.image fun x => z + x) (n := n') (u := cross n l) (p := z + p) (q := z + q) (r := z + r) (s := z + s) (o := t) (μ := μ) (ν := ν) ?_ ?_ ?_ ?_ ?_
    (hull hp) (hull hq) (hull hr) (hull hs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [← image_union]; exact hH.image_add z)).isLocallyRupert
  · exact neg_ne_zero.2 (smul_ne_zero hk.ne' hn)
  · intro h0; rw [h0, inner_zero_right] at hmd; exact lt_irrefl _ hmd
  · rw [hn', inner_neg_left, real_inner_smul_left, ParallelFaces.inner_left_cross]; ring
  · simp only [forall_mem_image, e1]
    intro x hx
    rw [hF x hx, inv_mul_cancel₀ (sub_pos.2 hab).ne']
  · simp only [forall_mem_image, e1]
    intro x hx
    rw [hG x hx, sub_self, mul_zero]
  · rw [e2, e2]; exact mul_lt_mul_of_pos_left h1 hkN
  · rw [e2, e2]; exact mul_lt_mul_of_pos_left h2 hkN
  · simp only [forall_mem_image, e2, mul_le_mul_iff_right₀ hkN]; exact bF
  · simp only [forall_mem_image, e2, mul_le_mul_iff_right₀ hkN]; exact bG
  · rw [e3]; exact tp
  · rw [e3]; exact tr
  · rw [e3]; exact tq
  · rw [e3]; exact ts
  · rw [e3, e2]; linarith only [hline p, mul_nonpos_of_nonpos_of_nonneg hρ.le (sub_nonneg.2 mp)]
  · rw [e3, e2]; linarith [hline q, mul_nonpos_of_nonpos_of_nonneg hρ.le (sub_nonneg.2 mq)]
  · rw [e3, e2]; linarith only [hline r, mul_nonneg_of_nonpos_of_nonpos hρ.le (sub_nonpos.2 mr)]
  · rw [e3, e2]; linarith only [hline s, mul_nonneg_of_nonpos_of_nonpos hρ.le (sub_nonpos.2 ms)]
  · simp only [exists_mem_image, e2, e3]
    refine hw.imp ?_ ?_ <;> rintro ⟨w, hw, h⟩ <;> refine ⟨w, hw, ?_⟩
    · linarith only [hline w, mul_neg_of_neg_of_pos hρ (sub_pos.2 h)]
    · linarith only [hline w, mul_pos_of_neg_of_neg hρ (sub_neg.2 h)]

theorem of_lt {M F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : a < b) (h : Chords F G n l p q r s a b t)
    (hmn : ⟪m, n⟫ = 0) (hmd : ⟪m, cross n l⟫ ≠ 0) (mp : c ≤ ⟪m, p⟫) (mq : c ≤ ⟪m, q⟫) (mr : ⟪m, r⟫ ≤ c) (ms : ⟪m, s⟫ ≤ c)
    (hw : (∃ w ∈ F, c < ⟪m, w⟫) ∨ ∃ w ∈ G, ⟪m, w⟫ < c) (hH : Hidden (F ∪ G) M (cross n l)) :
    IsLocallyRupert (F ∪ G ∪ M) := by
  rcases lt_or_gt_of_ne hmd with h0 | h0
  · exact of_sign hab h hmn h0 mp mq mr ms hw hH
  · exact of_sign hab h.flip hmn (by rw [cross_neg_right, inner_neg_right]; linarith only [h0]) mq mp ms mr hw (by rw [cross_neg_right]; exact hH.neg)

theorem of_ne {M F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : a ≠ b) (h : Chords F G n l p q r s a b t)
    (hmn : ⟪m, n⟫ = 0) (hmd : ⟪m, cross n l⟫ ≠ 0) (mp : c ≤ ⟪m, p⟫) (mq : c ≤ ⟪m, q⟫) (mr : ⟪m, r⟫ ≤ c) (ms : ⟪m, s⟫ ≤ c)
    (hw : (∃ w ∈ F, c < ⟪m, w⟫) ∨ ∃ w ∈ G, ⟪m, w⟫ < c) (hH : Hidden (F ∪ G) M (cross n l)) :
    IsLocallyRupert (F ∪ G ∪ M) := by
  rcases lt_or_gt_of_ne hab with h0 | h0
  · exact of_lt h0 h hmn hmd mp mq mr ms hw hH
  · rw [union_comm F G] at hH ⊢
    refine of_lt (m := -m) (c := -c) h0 h.swap (by rw [inner_neg_left, hmn, neg_zero]) (by rwa [inner_neg_left, neg_ne_zero]) ?_ ?_ ?_ ?_ ?_ hH <;>
      simp only [inner_neg_left, neg_le_neg_iff, neg_lt_neg_iff]
    exacts [mr, ms, mp, mq, hw.symm]

/-- The plane is not parallel to the view. -/
theorem of_line {M F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : a ≠ b) (h : Chords F G n l p q r s a b t)
    (hmn : ⟪m, n⟫ = 0) (hmd : ⟪m, cross n l⟫ ≠ 0) (mp : c ≤ ⟪m, p⟫) (mq : c ≤ ⟪m, q⟫) (mr : ⟪m, r⟫ ≤ c) (ms : ⟪m, s⟫ ≤ c)
    (hoff : ∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c) (hH : Hidden (F ∪ G) M (cross n l)) :
    IsLocallyRupert (F ∪ G ∪ M) := by
  by_cases hw : (∃ w ∈ F, c < ⟪m, w⟫) ∨ ∃ w ∈ G, ⟪m, w⟫ < c
  · exact of_ne hab h hmn hmd mp mq mr ms hw hH
  -- the four points are on the plane, and we can exchange its two sides
  push Not at hw
  obtain ⟨w1, w2⟩ := hw
  have w3 : ∀ x ∈ G, ⟪-m, x⟫ ≤ -c := fun x hx => by rw [inner_neg_left]; exact neg_le_neg (w2 x hx)
  have p1 := CommonDepth.le_of_mem_hull w1 h.hp
  have q1 := CommonDepth.le_of_mem_hull w1 h.hq
  have r1 := CommonDepth.le_of_mem_hull w3 h.hr
  have s1 := CommonDepth.le_of_mem_hull w3 h.hs
  rw [inner_neg_left] at r1 s1
  refine of_ne (m := -m) (c := -c) hab h (by rw [inner_neg_left, hmn, neg_zero]) (by rwa [inner_neg_left, neg_ne_zero]) ?_ ?_ ?_ ?_ ?_ hH <;>
    simp only [inner_neg_left, neg_le_neg_iff, neg_lt_neg_iff]
  · exact p1
  · exact q1
  · linarith
  · linarith
  · obtain ⟨x, hx, hne⟩ := hoff
    rcases mem_union.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, lt_of_le_of_ne (w1 x hx) hne⟩
    · exact Or.inr ⟨x, hx, lt_of_le_of_ne (w2 x hx) hne.symm⟩

theorem of_chords {M F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : a ≠ b) (h : Chords F G n l p q r s a b t)
    (hmn : ⟪m, n⟫ = 0) (mp : c ≤ ⟪m, p⟫) (mq : c ≤ ⟪m, q⟫) (mr : ⟪m, r⟫ ≤ c) (ms : ⟪m, s⟫ ≤ c)
    (hoff : ∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c) (hH : Hidden (F ∪ G) M (cross n l)) :
    IsLocallyRupert (F ∪ G ∪ M) := by
  by_cases hmd : ⟪m, cross n l⟫ = 0
  swap
  · exact of_line hab h hmn hmd mp mq mr ms hoff hH
  -- the plane is parallel to the view: turn it a little
  have hl : l ≠ 0 := by rintro rfl; have := h.h1; simp at this
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := ParallelFaces.inner_eq_of_mem_convexHull h.hF h.hp
    have h2 := ParallelFaces.inner_eq_of_mem_convexHull h.hG h.hr
    simp only [inner_zero_left] at h1 h2
    exact hab (h1.symm.trans h2)
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hL : 0 < ⟪l, l⟫ := real_inner_self_pos.2 hl
  set d := cross n l with hd
  have hdd : 0 < ⟪d, d⟫ := by
    rw [hd, ParallelFaces.inner_cross_self, h.hnl]
    have := mul_pos hN hL
    linarith
  have hdn : ⟪d, n⟫ = 0 := by rw [real_inner_comm]; exact ParallelFaces.inner_left_cross n l
  have fr : ∀ x, ⟪m, x⟫ = ⟪l, m⟫ / ⟪l, l⟫ * ⟪l, x⟫ := fun x => by
    have fr : ⟪n, n⟫ * ⟪l, l⟫ * ⟪m, x⟫ = ⟪d, m⟫ * ⟪d, x⟫ + ⟪l, l⟫ * (⟪n, m⟫ * ⟪n, x⟫) + ⟪n, n⟫ * (⟪l, m⟫ * ⟪l, x⟫) :=
      SidePlane.frame h.hnl m x
    rw [real_inner_comm m n, hmn, real_inner_comm m d, hmd] at fr
    refine mul_left_cancel₀ (mul_pos hN hL).ne' ?_
    rw [fr]
    field_simp
    ring
  set κ := ⟪l, m⟫ / ⟪l, l⟫ with hκ
  have gen : ∀ σ : ℝ, σ ≠ 0 → c + σ * t ≤ ⟪m, p⟫ + σ * ⟪d, p⟫ → c + σ * t ≤ ⟪m, q⟫ + σ * ⟪d, q⟫ → ⟪m, r⟫ + σ * ⟪d, r⟫ ≤ c + σ * t →
      ⟪m, s⟫ + σ * ⟪d, s⟫ ≤ c + σ * t → (c + σ * t < ⟪m, p⟫ + σ * ⟪d, p⟫ ∨ c + σ * t < ⟪m, q⟫ + σ * ⟪d, q⟫) → IsLocallyRupert (F ∪ G ∪ M) := by
    intro σ hσ k1 k2 k3 k4 k5
    have im : ∀ x, ⟪m + σ • d, x⟫ = ⟪m, x⟫ + σ * ⟪d, x⟫ := fun x => by rw [inner_add_left, real_inner_smul_left]
    refine of_line (m := m + σ • d) (c := c + σ * t) hab h (by rw [im, hmn, hdn]; ring) (by rw [im, ← hd, hmd, zero_add]; exact mul_ne_zero hσ hdd.ne')
      (by rw [im]; exact k1) (by rw [im]; exact k2) (by rw [im]; exact k3) (by rw [im]; exact k4) ?_ hH
    by_contra! hc
    have hc' : ∀ x ∈ F, ⟪m + σ • d, x⟫ = c + σ * t := fun x hx => hc x (mem_union_left _ hx)
    have a1 := ParallelFaces.inner_eq_of_mem_convexHull hc' h.hp
    have a2 := ParallelFaces.inner_eq_of_mem_convexHull hc' h.hq
    rw [im] at a1 a2
    rcases k5 with k | k
    · exact k.ne' a1
    · exact k.ne' a2
  have tp := h.tp
  have tq := h.tq
  have tr := h.tr
  have ts := h.ts
  rw [← hd] at tp tq tr ts
  rcases lt_trichotomy κ 0 with hs | hs | hs
  · -- `F` is on the left
    have w1 : 0 < κ * (⟪l, q⟫ - ⟪l, p⟫) := mul_pos_of_neg_of_neg hs (sub_neg.2 h.h1)
    have w2 : κ * (⟪l, r⟫ - ⟪l, s⟫) < 0 := mul_neg_of_neg_of_pos hs (sub_pos.2 h.h2)
    obtain ⟨ε, ⟨k1, k2⟩, hε⟩ := (((ev_lt (f := fun ε => ε * (t - ⟪d, q⟫)) (g := fun _ => κ * (⟪l, q⟫ - ⟪l, p⟫)) (by fun_prop) (by fun_prop) (by simpa using w1)).and
      (ev_lt (f := fun ε => κ * (⟪l, r⟫ - ⟪l, s⟫) + ε * (⟪d, r⟫ - t)) (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using w2))).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hε : 0 < ε := hε
    have m1 := mul_pos hε (sub_pos.2 tp)
    have m2 := mul_pos hε (sub_pos.2 ts)
    have := fr p; have := fr q; have := fr r; have := fr s
    exact gen ε hε.ne' (by linarith) (by linarith) (by linarith) (by linarith only [ms, m2]) (Or.inl (by linarith only [mp, m1]))
  · obtain ⟨x, -, hx⟩ := hoff
    have z : ∀ x, ⟪m, x⟫ = 0 := fun x => by rw [fr, hs, zero_mul]
    rw [z] at mp mr hx
    exact absurd (le_antisymm mr mp) hx
  · have w1 : 0 < κ * (⟪l, p⟫ - ⟪l, q⟫) := mul_pos hs (sub_pos.2 h.h1)
    have w2 : 0 < κ * (⟪l, r⟫ - ⟪l, s⟫) := mul_pos hs (sub_pos.2 h.h2)
    obtain ⟨ε, ⟨k1, k2⟩, hε⟩ := (((ev_lt (f := fun ε => ε * (⟪d, p⟫ - t)) (g := fun _ => κ * (⟪l, p⟫ - ⟪l, q⟫)) (by fun_prop) (by fun_prop) (by simpa using w1)).and
      (ev_lt (f := fun ε => ε * (t - ⟪d, s⟫)) (g := fun _ => κ * (⟪l, r⟫ - ⟪l, s⟫)) (by fun_prop) (by fun_prop) (by simpa using w2))).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hε : 0 < ε := hε
    have m1 := mul_pos hε (sub_pos.2 tq)
    have m2 := mul_pos hε (sub_pos.2 tr)
    have := fr p; have := fr q; have := fr r; have := fr s
    exact gen (-ε) (neg_ne_zero.2 hε.ne') (by linarith) (by linarith only [mq, m1]) (by linarith only [mr, m2]) (by linarith)
      (Or.inr (by linarith))

theorem _root_.MinimalityExtra.touchingChordsWithHiddenVerticesIsLocallyRupert : TouchingChordsWithHiddenVerticesIsLocallyRupert := by
  intro F G M n l m p q r s a b c t hab hF hG hnl h1 h2 hp hq hr hs bF bG tp tr tq ts hmn mp mq mr ms hoff hM
  exact of_chords hab ⟨hF, hG, hnl, h1, h2, hp, hq, hr, hs, bF, bG, tp, tr, tq, ts⟩ hmn mp mq mr ms hoff hM

theorem _root_.MinimalityExtra.touchingChordsIsLocallyRupert : TouchingChordsIsLocallyRupert := by
  intro F G n l m p q r s a b c t hab hF hG hnl h1 h2 hp hq hr hs bF bG tp tr tq ts hmn mp mq mr ms hoff
  simpa using touchingChordsWithHiddenVerticesIsLocallyRupert F G ∅ n l m p q r s a b c t hab hF hG hnl h1 h2 hp hq hr hs bF bG tp tr tq ts hmn mp mq mr ms
    hoff (hidden_empty _ _)

end MinimalityExtra.TouchingChords
