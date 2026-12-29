module

public import MinimalityExtra.EdgeMeetsPlaneUnimodal
public import Rupert.Local

/-!
# The level views of an edge and a kite

Coordinates for `EdgeThroughThePlaneOfItsShadowIsLocallyRupert`: The edge is on the vertical axis, from `(0, 0, -b)` to `(0, 0, p)`, and the three other corners `Q = (q, 0, 0)`, `A`, `C` are level. There are two
more points `D`, `E`. In a level view the edge is the left side of the shadow and `Q` is on the right. We list the orders of the heights that make it unimodal. `Near u v` are the views next to `u`, tilted
in the direction `v`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeMeetsPlane

/-! ### Coordinates -/

noncomputable def pt (x y z : ℝ) : ℝ³ := !₂[x, y, z]

@[simp] theorem pt_0 (x y z : ℝ) : pt x y z 0 = x := rfl
@[simp] theorem pt_1 (x y z : ℝ) : pt x y z 1 = y := rfl
@[simp] theorem pt_2 (x y z : ℝ) : pt x y z 2 = z := rfl

theorem inner_pt (a b c x y z : ℝ) : ⟪pt a b c, pt x y z⟫ = a * x + b * y + c * z := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The views `w` next to `u + ε v`, for small `ε > 0`. -/
noncomputable def Near (u v : ℝ³) : Filter ℝ³ := (𝓝[>] (0 : ℝ)).bind fun ε => 𝓝 (u + ε • v)

theorem locallyRupert_of_near {V : Finset ℝ³} (hV : ¬ Collinear ℝ (V : Set ℝ³)) {u v : ℝ³} (h : ∀ᶠ w in Near u v, OneTop V w) : IsLocallyRupert V := by
  obtain ⟨ε, hε⟩ := (Filter.eventually_bind.1 h).exists
  exact locallyRupert_of_oneTop hV hε

theorem near_pos {u v : ℝ³} (f : ℝ³ → ℝ) (hf : Continuous f) (e : ∀ ε : ℝ, f (u + ε • v) = f u + ε * f v) (h : 0 < f u ∨ f u = 0 ∧ 0 < f v) : ∀ᶠ w in Near u v, 0 < f w := by
  refine Filter.eventually_bind.2 ?_
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f (u + ε • v) := by
    simp only [e]
    rcases h with h | ⟨h, h'⟩
    · refine nhdsWithin_le_nhds ?_
      have c : Continuous fun ε : ℝ => f u + ε * f v := by fun_prop
      exact c.continuousAt.eventually_const_lt (by simpa using h)
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      rw [h, zero_add]; exact mul_pos ε0 h'
  exact this.mono fun ε hε => hf.continuousAt.eventually_const_lt hε

theorem T_continuous (a b c : ℝ³) : Continuous fun w => T w a b c := by
  simp only [T_eq]; fun_prop

theorem near_T {u v a b c : ℝ³} (h : 0 < T u a b c ∨ T u a b c = 0 ∧ 0 < T v a b c) : ∀ᶠ w in Near u v, 0 < T w a b c :=
  near_pos (fun w => T w a b c) (T_continuous a b c) (fun ε => T_add u v a b c ε) h

theorem near_lt {u v a b : ℝ³} (h : ⟪u, a⟫ < ⟪u, b⟫ ∨ ⟪u, a⟫ = ⟪u, b⟫ ∧ ⟪v, a⟫ < ⟪v, b⟫) : ∀ᶠ w in Near u v, ⟪w, a⟫ < ⟪w, b⟫ := by
  have := near_pos (u := u) (v := v) (fun w => ⟪w, b⟫ - ⟪w, a⟫) (by fun_prop) (fun ε => by simp only [inner_add_left, real_inner_smul_left]; ring)
    (h.imp sub_pos.2 fun h => ⟨sub_eq_zero.2 h.1.symm, sub_pos.2 h.2⟩)
  exact this.mono fun w h => sub_pos.1 h

theorem not_outer {V : Finset ℝ³} {w a b c x : ℝ³} (ha : a ∈ convexHull ℝ (V : Set ℝ³)) (hb : b ∈ convexHull ℝ (V : Set ℝ³)) (hc : c ∈ convexHull ℝ (V : Set ℝ³))
    (h1 : 0 < T w a b x) (h2 : 0 < T w b c x) (h3 : 0 < T w c a x) : ¬ Outer V w x := fun h => absurd (h a ha b hb c hc h1 h2) (not_le.2 h3)

/-- The numbers: the edge from `(0, 0, -b)` to `(0, 0, p)`, and the corners `(q, 0, 0)`, `(a₁, a₂, 0)`, `(c₁, -c₂, 0)`. The angles at the last two corners are at least 90 degrees. -/
structure Kite (b p q a₁ a₂ c₁ c₂ : ℝ) : Prop where
  b0 : 0 < b
  p0 : 0 < p
  q0 : 0 < q
  a0 : 0 < a₂
  c0 : 0 < c₂
  a : a₂ ^ 2 ≤ a₁ * (q - a₁)
  c : c₂ ^ 2 ≤ c₁ * (q - c₁)

/-- A point strictly inside the shadow. -/
structure In (q a₁ a₂ c₁ c₂ d₁ d₂ : ℝ) : Prop where
  oa : d₂ * a₁ < a₂ * d₁
  oc : -d₂ * c₁ < c₂ * d₁
  aq : d₂ * (q - a₁) < a₂ * (q - d₁)
  cq : -d₂ * (q - c₁) < c₂ * (q - d₁)

noncomputable def solid (b p q a₁ a₂ c₁ c₂ : ℝ) (D E : ℝ³) : Finset ℝ³ := {pt 0 0 (-b), pt 0 0 p, pt q 0 0, pt a₁ a₂ 0, pt c₁ (-c₂) 0, D, E}

variable {b p q a₁ a₂ c₁ c₂ d₁ d₂ d₃ e₁ e₂ e₃ : ℝ} {D E : ℝ³}

theorem Kite.a1 (K : Kite b p q a₁ a₂ c₁ c₂) : 0 < a₁ ∧ a₁ < q := by
  have h := K.a; have h0 := pow_pos K.a0 2; have q0 := K.q0
  constructor <;> by_contra k <;> push Not at k <;> nlinarith

theorem Kite.c1 (K : Kite b p q a₁ a₂ c₁ c₂) : 0 < c₁ ∧ c₁ < q := by
  have h := K.c; have h0 := pow_pos K.c0 2; have q0 := K.q0
  constructor <;> by_contra k <;> push Not at k <;> nlinarith

theorem In.d1 (K : Kite b p q a₁ a₂ c₁ c₂) (I : In q a₁ a₂ c₁ c₂ d₁ d₂) : 0 < d₁ ∧ d₁ < q := by
  obtain ⟨a1, a2⟩ := K.a1; obtain ⟨c1, c2⟩ := K.c1
  have a0 := K.a0; have c0 := K.c0
  rcases le_total 0 d₂ with h | h
  · exact ⟨pos_of_mul_pos_right ((mul_nonneg h a1.le).trans_lt I.oa) a0.le, by
      linarith [pos_of_mul_pos_right ((mul_nonneg h (sub_pos.2 a2).le).trans_lt I.aq) a0.le]⟩
  · exact ⟨pos_of_mul_pos_right ((mul_nonneg (neg_nonneg.2 h) c1.le).trans_lt I.oc) c0.le, by
      linarith [pos_of_mul_pos_right ((mul_nonneg (neg_nonneg.2 h) (sub_pos.2 c2).le).trans_lt I.cq) c0.le]⟩

theorem In.d2 (K : Kite b p q a₁ a₂ c₁ c₂) (I : In q a₁ a₂ c₁ c₂ d₁ d₂) : -c₂ < d₂ ∧ d₂ < a₂ := by
  have h1 : q * d₂ < q * a₂ := by linarith [I.oa, I.aq]
  have h2 : q * -d₂ < q * c₂ := by linarith [I.oc, I.cq]
  have := lt_of_mul_lt_mul_left h1 K.q0.le
  have := lt_of_mul_lt_mul_left h2 K.q0.le
  constructor <;> linarith

theorem solid_not_collinear (hb : -b < p) (hq : q ≠ 0) : ¬ Collinear ℝ (solid b p q a₁ a₂ c₁ c₂ D E : Set ℝ³) := by
  intro h
  rw [collinear_iff_of_mem (p₀ := pt 0 0 (-b)) (by simp [solid])] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv (pt 0 0 p) (by simp [solid])
  obtain ⟨s, hs⟩ := hv (pt q 0 0) (by simp [solid])
  have r0 := congrArg (fun x : ℝ³ => x 0) hr
  have r2 := congrArg (fun x : ℝ³ => x 2) hr
  have s0 := congrArg (fun x : ℝ³ => x 0) hs
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_0, pt_2, add_zero] at r0 r2 s0
  rcases mul_eq_zero.1 r0.symm with h | h
  · rw [h] at r2; linarith
  · rw [h, mul_zero] at s0; exact hq s0

theorem solid_swap : solid b p q a₁ a₂ c₁ c₂ D E = solid b p q a₁ a₂ c₁ c₂ E D := by
  ext x; simp only [solid, mem_insert, mem_singleton]; tauto

theorem mem_hull {V : Finset ℝ³} {x : ℝ³} (h : x ∈ V) : x ∈ convexHull ℝ (V : Set ℝ³) := subset_convexHull ℝ _ h

/-- A mirror image. -/
theorem locallyRupert_mirror {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {V : Finset ℝ³} (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => pt (x 0) (s * x 1) (t * x 2)) := by
  have hM : Matrix.diagonal ![1, s, t] ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.mul_apply]
  have := isLocallyRupert_image_similarity 0 1 one_ne_zero _ hM V h
  convert this using 2
  funext x
  ext i
  fin_cases i <;> simp [pt, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-! ### Views in the level plane -/

/-- The view `(w₂, -w₁, 0)`: the horizontal coordinate on the screen is the product with `(w₁, w₂, 0)`. The corners `A`, `C` are strictly inside the triangle `B Q P`. -/
theorem level_view (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) {w₁ w₂ : ℝ} (wA : 0 < w₁ * a₁ + w₂ * a₂) (wC : 0 < w₁ * c₁ - w₂ * c₂)
    (wAQ : w₁ * a₁ + w₂ * a₂ < w₁ * q) (wCQ : w₁ * c₁ - w₂ * c₂ < w₁ * q) (v : ℝ³) :
    (0 < w₁ * d₁ + w₂ * d₂ ∧ w₁ * d₁ + w₂ * d₂ < w₁ * q ∧ 0 < w₁ * e₁ + w₂ * e₂ ∧ w₁ * e₁ + w₂ * e₂ < w₁ * q) ∧
    ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, (∀ x ∈ solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃), Outer (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w x →
        x = pt 0 0 (-b) ∨ x = pt 0 0 p ∨ x = pt q 0 0 ∨ x = pt d₁ d₂ d₃ ∨ x = pt e₁ e₂ e₃) ∧
      0 < T w (pt 0 0 (-b)) (pt q 0 0) (pt 0 0 p) ∧ 0 < T w (pt 0 0 (-b)) (pt d₁ d₂ d₃) (pt 0 0 p) ∧ 0 < T w (pt 0 0 (-b)) (pt e₁ e₂ e₃) (pt 0 0 p) := by
  have b0 := K.b0; have p0 := K.p0; have a0 := K.a0; have c0 := K.c0
  have w1 : 0 < w₁ := by
    have : 0 < w₁ * q := wA.trans wAQ
    exact pos_of_mul_pos_left this K.q0.le
  have key : ∀ {x y : ℝ}, In q a₁ a₂ c₁ c₂ x y → 0 < w₁ * x + w₂ * y ∧ w₁ * x + w₂ * y < w₁ * q := by
    intro x y I
    rcases le_total 0 y with h | h
    · constructor
      · refine pos_of_mul_pos_right (a := a₂) ?_ a0.le
        have := mul_pos w1 (sub_pos.2 I.oa); have := mul_nonneg h wA.le
        linarith
      · have : 0 < a₂ * (w₁ * q - (w₁ * x + w₂ * y)) := by
          have := mul_pos w1 (sub_pos.2 I.aq); have := mul_nonneg h (sub_pos.2 wAQ).le
          linarith
        linarith [pos_of_mul_pos_right this a0.le]
    · constructor
      · refine pos_of_mul_pos_right (a := c₂) ?_ c0.le
        have := mul_pos w1 (sub_pos.2 I.oc); have := mul_nonneg (neg_nonneg.2 h) wC.le
        linarith
      · have : 0 < c₂ * (w₁ * q - (w₁ * x + w₂ * y)) := by
          have := mul_pos w1 (sub_pos.2 I.cq); have := mul_nonneg (neg_nonneg.2 h) (sub_pos.2 wCQ).le
          linarith
        linarith [pos_of_mul_pos_right this c0.le]
  obtain ⟨d1, d2⟩ := key ID
  obtain ⟨e1, e2⟩ := key IE
  refine ⟨⟨d1, d2, e1, e2⟩, ?_⟩
  have side : ∀ {x y z : ℝ}, 0 < w₁ * x + w₂ * y → 0 < T (pt w₂ (-w₁) 0) (pt 0 0 (-b)) (pt x y z) (pt 0 0 p) := fun {x y z} h => by
    simp only [T_eq, pt_0, pt_1, pt_2]
    have := mul_pos h (add_pos b0 p0); linarith
  have q1 : 0 < w₁ * q + w₂ * 0 := by linarith
  filter_upwards [near_T (.inl (side q1)), near_T (.inl (side (z := d₃) d1)), near_T (.inl (side (z := e₃) e1)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt a₁ a₂ 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 wAQ); linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt q 0 0) (b := pt 0 0 p) (c := pt a₁ a₂ 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 (sub_pos.2 wAQ); linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 p) (b := pt 0 0 (-b)) (c := pt a₁ a₂ 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos (add_pos b0 p0) wA; linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt c₁ (-c₂) 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 wCQ); linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt q 0 0) (b := pt 0 0 p) (c := pt c₁ (-c₂) 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 (sub_pos.2 wCQ); linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 p) (b := pt 0 0 (-b)) (c := pt c₁ (-c₂) 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos (add_pos b0 p0) wC; linarith))]
    with w f1 f2 f3 A1 A2 A3 C1 C2 C3
  refine ⟨fun x hx ox => ?_, f1, f2, f3⟩
  have mB : pt 0 0 (-b) ∈ solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := by simp [solid]
  have mP : pt 0 0 p ∈ solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := by simp [solid]
  have mQ : pt q 0 0 ∈ solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := by simp [solid]
  simp only [solid, mem_insert, mem_singleton] at hx
  rcases hx with h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · subst h; exact absurd ox (not_outer (mem_hull mB) (mem_hull mQ) (mem_hull mP) A1 A2 A3)
  · subst h; exact absurd ox (not_outer (mem_hull mB) (mem_hull mQ) (mem_hull mP) C1 C2 C3)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- The heights for two points above `O Q`, in the order `B, Q, E, D, P`: six cases that are unimodal. -/
def UpperHeights (V : Finset ℝ³) (w B P Q D E : ℝ³) : Prop :=
  (⟪w, P⟫ < ⟪w, B⟫ ∧ ⟪w, B⟫ < ⟪w, Q⟫ ∧ (⟪w, D⟫ < ⟪w, E⟫ ∨ ⟪w, Q⟫ < ⟪w, E⟫ ∨ ⟪w, D⟫ < ⟪w, P⟫ ∨ ¬ Outer V w D ∨ ¬ Outer V w E)) ∨
  (⟪w, Q⟫ < ⟪w, B⟫ ∧ ⟪w, B⟫ < ⟪w, P⟫ ∧ ⟪w, E⟫ < ⟪w, D⟫) ∨
  (⟪w, B⟫ < ⟪w, Q⟫ ∧ ⟪w, Q⟫ < ⟪w, E⟫ ∧ ⟪w, B⟫ < ⟪w, P⟫ ∧ ⟪w, P⟫ < ⟪w, D⟫ ∧ ⟪w, D⟫ < ⟪w, E⟫) ∨
  (⟪w, Q⟫ < ⟪w, B⟫ ∧ ⟪w, E⟫ < ⟪w, Q⟫ ∧ ⟪w, P⟫ < ⟪w, B⟫ ∧ ⟪w, D⟫ < ⟪w, P⟫ ∧ ⟪w, E⟫ < ⟪w, D⟫) ∨
  (¬ Outer V w D ∧ ⟪w, B⟫ < ⟪w, P⟫ ∧ ⟪w, Q⟫ < ⟪w, E⟫) ∨ (¬ Outer V w E ∧ ⟪w, P⟫ < ⟪w, B⟫ ∧ ⟪w, D⟫ < ⟪w, Q⟫)

theorem UpperHeights.flat {V : Finset ℝ³} {w B P Q D E : ℝ³} (h : UpperHeights V w B P Q D E) :
    (Outer V w E → Outer V w D → Flat w B Q E D) ∧ (Outer V w E → Flat w B Q E P) ∧ (Outer V w D → Flat w B Q D P) ∧
    (Outer V w E → Outer V w D → Flat w B E D P) ∧ (Outer V w E → Outer V w D → Flat w Q E D P) := by
  unfold Flat
  rcases h with ⟨h1, h2, h3 | h3 | h3 | h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  all_goals
    refine ⟨fun oE oD => ?_, fun oE => ?_, fun oD => ?_, fun oE oD => ?_, fun oE oD => ?_⟩
    all_goals first
      | exact absurd oD ‹_›
      | exact absurd oE ‹_›
      | (constructor <;> rintro ⟨k1, k2, k3, k4⟩ <;> linarith)

/-- The foot of the edge is between its ends. -/
theorem foot_eq (b0 : 0 < b) (p0 : 0 < p) : pt 0 0 0 = (1 - b / (b + p)) • pt 0 0 (-b) + (b / (b + p)) • pt 0 0 p := by
  have bp : b + p ≠ 0 := (add_pos b0 p0).ne'
  ext i
  fin_cases i
  · simp [pt]
  · simp [pt]
  · change (0 : ℝ) = (1 - b / (b + p)) * (-b) + b / (b + p) * p
    field_simp; ring

theorem upper_view (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 < d₃) (e0 : 0 < e₃) (v : ℝ³)
    (ho : ∀ᶠ w in Near (pt 0 (-1) 0) v, Outer (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w (pt d₁ d₂ d₃) → Outer (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w (pt e₁ e₂ e₃) → 0 < T w (pt 0 0 0) (pt e₁ e₂ e₃) (pt d₁ d₂ d₃))
    (hh : ∀ᶠ w in Near (pt 0 (-1) 0) v, UpperHeights (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) w (pt 0 0 (-b)) (pt 0 0 p) (pt q 0 0) (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0
  obtain ⟨a1, a2⟩ := K.a1; obtain ⟨c1, c2⟩ := K.c1
  obtain ⟨d1, d2⟩ := ID.d1 K; obtain ⟨e1, e2⟩ := IE.d1 K
  obtain ⟨-, L⟩ := level_view (d₃ := d₃) (e₃ := e₃) K ID IE (w₁ := 1) (w₂ := 0) (by linarith) (by linarith) (by linarith) (by linarith) v
  have nc := solid_not_collinear (a₁ := a₁) (a₂ := a₂) (c₁ := c₁) (c₂ := c₂) (D := pt d₁ d₂ d₃) (E := pt e₁ e₂ e₃) (show -b < p by linarith) K.q0.ne'
  obtain ⟨V, hV⟩ : ∃ V, V = solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := ⟨_, rfl⟩
  have mB : pt 0 0 (-b) ∈ V := by simp [hV, solid]
  have mP : pt 0 0 p ∈ V := by simp [hV, solid]
  have mQ : pt q 0 0 ∈ V := by simp [hV, solid]
  have mD : pt d₁ d₂ d₃ ∈ V := by simp [hV, solid]
  have mE : pt e₁ e₂ e₃ ∈ V := by simp [hV, solid]
  rw [← hV] at L ho hh nc ⊢
  refine locallyRupert_of_near nc (u := pt 0 (-1) 0) (v := v) ?_
  filter_upwards [L, ho, hh,
    near_T (u := pt 0 (-1) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt d₁ d₂ d₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 d2); have := mul_pos K.q0 d0; linarith)),
    near_T (u := pt 0 (-1) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt e₁ e₂ e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 e2); have := mul_pos K.q0 e0; linarith)),
    near_T (u := pt 0 (-1) 0) (v := v) (a := pt 0 0 0) (b := pt q 0 0) (c := pt e₁ e₂ e₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos K.q0 e0; linarith))]
    with w ⟨cov, f1, f2, f3⟩ ho hh g1 g2 g3
  obtain ⟨F1, F2, F3, F4, F5⟩ := hh.flat
  have bp : 0 < b + p := add_pos b0 p0
  refine upper (θ := b / (b + p)) (O := pt 0 0 0) (foot_eq b0 p0) (div_pos b0 bp) ((div_lt_one bp).2 (by linarith)) mB mP mQ mD mE
    (fun x hx ox => by rcases cov x hx ox with h | h | h | h | h
                       exacts [.inl h, .inr (.inr (.inr (.inr h))), .inr (.inl h), .inr (.inr (.inr (.inl h))), .inr (.inr (.inl h))]) f1 f2 f3 g1 g2 (fun _ _ => g3) ho F1 F2 F3 F4 F5

/-- The heights for `D` above and `E` below `O Q`, in the order `B, E, Q, D, P`: four cases that are unimodal. -/
def MiddleHeights (w B P Q D E : ℝ³) : Prop :=
  (⟪w, B⟫ < ⟪w, D⟫ ∧ ⟪w, P⟫ < ⟪w, D⟫ ∧ ⟪w, B⟫ < ⟪w, E⟫ ∧ ⟪w, P⟫ < ⟪w, E⟫ ∧ ⟪w, D⟫ < ⟪w, Q⟫ ∧ ⟪w, E⟫ < ⟪w, Q⟫) ∨
  (⟪w, D⟫ < ⟪w, B⟫ ∧ ⟪w, D⟫ < ⟪w, P⟫ ∧ ⟪w, E⟫ < ⟪w, B⟫ ∧ ⟪w, E⟫ < ⟪w, P⟫ ∧ ⟪w, Q⟫ < ⟪w, D⟫ ∧ ⟪w, Q⟫ < ⟪w, E⟫) ∨
  (⟪w, D⟫ < ⟪w, B⟫ ∧ ⟪w, D⟫ < ⟪w, P⟫ ∧ ⟪w, D⟫ < ⟪w, Q⟫ ∧ ⟪w, B⟫ < ⟪w, E⟫ ∧ ⟪w, P⟫ < ⟪w, E⟫ ∧ ⟪w, Q⟫ < ⟪w, E⟫ ∧ ⟪w, P⟫ < ⟪w, B⟫) ∨
  (⟪w, E⟫ < ⟪w, B⟫ ∧ ⟪w, E⟫ < ⟪w, P⟫ ∧ ⟪w, E⟫ < ⟪w, Q⟫ ∧ ⟪w, B⟫ < ⟪w, D⟫ ∧ ⟪w, P⟫ < ⟪w, D⟫ ∧ ⟪w, Q⟫ < ⟪w, D⟫ ∧ ⟪w, B⟫ < ⟪w, P⟫)

theorem MiddleHeights.flat {w B P Q D E : ℝ³} (h : MiddleHeights w B P Q D E) : Flat w B E Q D ∧ Flat w B E Q P ∧ Flat w B E D P ∧ Flat w B Q D P ∧ Flat w E Q D P := by
  unfold Flat
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals constructor <;> rintro ⟨k1, k2, k3, k4⟩ <;> linarith

theorem middle_view (K : Kite b p q a₁ a₂ c₁ c₂) (ID : In q a₁ a₂ c₁ c₂ d₁ d₂) (IE : In q a₁ a₂ c₁ c₂ e₁ e₂) (d0 : 0 ≤ d₃) (e0 : e₃ ≤ 0) {w₁ w₂ : ℝ} (wA : 0 < w₁ * a₁ + w₂ * a₂) (wC : 0 < w₁ * c₁ - w₂ * c₂)
    (wAQ : w₁ * a₁ + w₂ * a₂ < w₁ * q) (wCQ : w₁ * c₁ - w₂ * c₂ < w₁ * q) (v : ℝ³)
    (hh : ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, MiddleHeights w (pt 0 0 (-b)) (pt 0 0 p) (pt q 0 0) (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) :
    IsLocallyRupert (solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃)) := by
  have b0 := K.b0; have p0 := K.p0
  obtain ⟨⟨d1, d2, e1, e2⟩, L⟩ := level_view (d₃ := d₃) (e₃ := e₃) K ID IE wA wC wAQ wCQ v
  have q1 : 0 < w₁ * q := d1.trans d2
  have nc := solid_not_collinear (a₁ := a₁) (a₂ := a₂) (c₁ := c₁) (c₂ := c₂) (D := pt d₁ d₂ d₃) (E := pt e₁ e₂ e₃) (show -b < p by linarith) K.q0.ne'
  obtain ⟨V, hV⟩ : ∃ V, V = solid b p q a₁ a₂ c₁ c₂ (pt d₁ d₂ d₃) (pt e₁ e₂ e₃) := ⟨_, rfl⟩
  rw [← hV] at L nc ⊢
  have mD : pt d₁ d₂ d₃ ∈ V := by simp [hV, solid]
  have mE : pt e₁ e₂ e₃ ∈ V := by simp [hV, solid]
  have mB : pt 0 0 (-b) ∈ V := by simp [hV, solid]
  have mP : pt 0 0 p ∈ V := by simp [hV, solid]
  have mQ : pt q 0 0 ∈ V := by simp [hV, solid]
  -- a level point is in the triangle `B Q P`
  have hid : ∀ {x y : ℝ}, 0 < w₁ * x + w₂ * y → w₁ * x + w₂ * y < w₁ * q → ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, ¬ Outer V w (pt x y 0) := fun {x y} h1 h2 => by
    filter_upwards [
      near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt x y 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 h2); linarith)),
      near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt q 0 0) (b := pt 0 0 p) (c := pt x y 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 (sub_pos.2 h2); linarith)),
      near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 p) (b := pt 0 0 (-b)) (c := pt x y 0) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos (add_pos b0 p0) h1; linarith))]
      with w k1 k2 k3 using not_outer (mem_hull mB) (mem_hull mQ) (mem_hull mP) k1 k2 k3
  have hoD : ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, Outer V w (pt d₁ d₂ d₃) → 0 < T w (pt 0 0 0) (pt q 0 0) (pt d₁ d₂ d₃) := by
    rcases d0.eq_or_lt with h | h
    · rw [← h]; exact (hid d1 d2).mono fun w k o => absurd o k
    · exact (near_T (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos q1 h; linarith))).mono fun w k _ => k
  have hoE : ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, Outer V w (pt e₁ e₂ e₃) → 0 < T w (pt 0 0 0) (pt e₁ e₂ e₃) (pt q 0 0) := by
    rcases e0.eq_or_lt with h | h
    · rw [h]; exact (hid e1 e2).mono fun w k o => absurd o k
    · exact (near_T (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos q1 (neg_pos.2 h); linarith))).mono fun w k _ => k
  have hoED : ∀ᶠ w in Near (pt w₂ (-w₁) 0) v, Outer V w (pt d₁ d₂ d₃) → Outer V w (pt e₁ e₂ e₃) → 0 < T w (pt 0 0 0) (pt e₁ e₂ e₃) (pt d₁ d₂ d₃) := by
    rcases d0.eq_or_lt with h | h
    · rw [← h]; exact (hid d1 d2).mono fun w k o => absurd o k
    · refine (near_T (.inl ?_)).mono fun w k _ _ => k
      simp only [T_eq, pt_0, pt_1, pt_2]
      have := mul_pos e1 h; have := mul_nonneg d1.le (neg_nonneg.2 e0)
      linarith
  refine locallyRupert_of_near nc (u := pt w₂ (-w₁) 0) (v := v) ?_
  filter_upwards [L, hoD, hoE, hoED, hh,
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt 0 0 (-b)) (b := pt q 0 0) (c := pt d₁ d₂ d₃) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos b0 (sub_pos.2 d2); have := mul_nonneg q1.le d0; linarith)),
    near_T (u := pt w₂ (-w₁) 0) (v := v) (a := pt e₁ e₂ e₃) (b := pt q 0 0) (c := pt 0 0 p) (.inl (by simp only [T_eq, pt_0, pt_1, pt_2]; have := mul_pos p0 (sub_pos.2 e2); have := mul_nonneg q1.le (neg_nonneg.2 e0); linarith))]
    with w ⟨cov, f1, f2, f3⟩ hD hE hED hh g1 g2
  obtain ⟨F1, F2, F3, F4, F5⟩ := hh.flat
  have bp : 0 < b + p := add_pos b0 p0
  refine middle (θ := b / (b + p)) (O := pt 0 0 0) (foot_eq b0 p0) (div_pos b0 bp) ((div_lt_one bp).2 (by linarith)) mB mP mQ mD mE
    (fun x hx ox => by rcases cov x hx ox with h | h | h | h | h
                       exacts [.inl h, .inr (.inr (.inr (.inr h))), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inl h)]) f1 f2 f3 g1 g2 hD hE hED (fun _ _ => F1) (fun _ => F2) (fun _ _ => F3) (fun _ => F4) fun _ _ => F5

end MinimalityExtra.EdgeMeetsPlane
