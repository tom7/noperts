module

public import Minimality.Type29.NeedleMotion

/-!
# Type 29: a motion near a view in which four vertices have equal depth

Seven points `o + r e₁ + l e₂ + d e₃` with `e₁, e₂, e₃` orthogonal and of equal length:

  I = (0, 0, 0),  J = (1, 0, 0),  V = (v, j, 0),  T = (-u, w, 0),  F = (p, 0, z),  G = (q, 0, -z'),  O = (ox, oy, oz).

Along `e₃` the points `I, J, V, T` have equal depth and are a convex quadrilateral, `F` and `G` are on its edge `I J`.
The view direction is `(ε, ε B, 1)` with `ε` small.  The rim is `I F J V T`, or `I F V T` if `F` hides `J` (possible only for
`p = 1`).  Every sign condition is a polynomial in `ε` whose first nonzero coefficient is positive.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.H29.TieMotion

/-! ### The scalar conditions -/

/-- The determinant of the shadows of `(a, b, c)` and `(a', b', c')`. -/
private def dt (ε B a b c a' b' c' : ℝ) : ℝ := (a - ε * c) * (b' - ε * B * c') - (b - ε * B * c) * (a' - ε * c')

/-- The determinant of the shadow of `(a, b, c)` and the velocity of the shadow of `(r, l, d)`. -/
private def wd (ε B L D E f u a b c r l d : ℝ) : ℝ :=
  (a - ε * c) * (ε * ((L - B) * (r + u) + D * d) - ε ^ 2 * (E - B * D * l)) -
    (b - ε * B * c) * (-d + ε * (1 / 2 - L * l - r) + ε ^ 2 * (f + D * l))

/-- `(r, l, d)` is a corner between `(r₁, l₁, d₁)` (next) and `(r₀, l₀, d₀)`, and its velocity points strictly into the angle. -/
private def Cor (ε B L D E f u r l d r₁ l₁ d₁ r₀ l₀ d₀ : ℝ) : Prop :=
  0 < dt ε B (r₁ - r) (l₁ - l) (d₁ - d) (r₀ - r) (l₀ - l) (d₀ - d) ∧
  0 < wd ε B L D E f u (r₁ - r) (l₁ - l) (d₁ - d) r l d ∧ 0 < wd ε B L D E f u (r - r₀) (l - l₀) (d - d₀) r l d

/-- The shadow of `(r, l, d)` is strictly inside the triangle of the three others. -/
private def Tri (ε B r l d r₀ l₀ d₀ r₁ l₁ d₁ r₂ l₂ d₂ : ℝ) : Prop :=
  0 < dt ε B (r₁ - r₀) (l₁ - l₀) (d₁ - d₀) (r₂ - r₀) (l₂ - l₀) (d₂ - d₀) ∧
  0 < dt ε B (r₁ - r₀) (l₁ - l₀) (d₁ - d₀) (r - r₀) (l - l₀) (d - d₀) ∧
  0 < dt ε B (r₂ - r₁) (l₂ - l₁) (d₂ - d₁) (r - r₁) (l - l₁) (d - d₁) ∧
  0 < dt ε B (r₀ - r₂) (l₀ - l₂) (d₀ - d₂) (r - r₂) (l - l₂) (d - d₂)

/-- A cubic polynomial is positive for small `ε > 0` if its first nonzero coefficient is (one of the first three). -/
private theorem evp {F : ℝ → ℝ} (A B C D : ℝ) (e : ∀ ε, F ε = A + ε * B + ε ^ 2 * C + ε ^ 3 * D)
    (h : 0 < A ∨ A = 0 ∧ (0 < B ∨ B = 0 ∧ 0 < C)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε := by
  have near : ∀ {g : ℝ → ℝ}, Continuous g → 0 < g 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε := fun hg h0 =>
    (hg.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · filter_upwards [near (g := fun ε => A + ε * B + ε ^ 2 * C + ε ^ 3 * D) (by fun_prop) (by simpa using h)] with ε h1
    rw [e]; exact h1
  · filter_upwards [self_mem_nhdsWithin, near (g := fun ε => B + ε * C + ε ^ 2 * D) (by fun_prop) (by simpa using h)]
      with ε h0 h1
    rw [e]; exact lt_of_lt_of_eq (mul_pos h0 h1) (by ring)
  · filter_upwards [self_mem_nhdsWithin, near (g := fun ε => C + ε * D) (by fun_prop) (by simpa using h)] with ε h0 h1
    rw [e]; exact lt_of_lt_of_eq (mul_pos (pow_pos h0 2) h1) (by ring)

variable {u v w j p q z z' ox oy oz : ℝ}

/-- The parameters: `L w = u + 1/2` if `j < w`, and `L = B` small if `w = j`.  `F` does not hide `J` exactly on the edge
(`hne`). -/
private theorem params (hu : 0 ≤ u) (hv : 1 ≤ v) (hwj : j ≤ w) (hj : 0 < j) (hp0 : 0 < p) (hp1 : p ≤ 1) (hz : 0 < z) :
    ∃ B δ D E f : ℝ, 0 < B ∧ 0 ≤ δ ∧ 0 < D ∧ B * z < p * D ∧ B * D * w < E ∧ B * (v - 1) ≠ j ∧
      (u = 0 ∨ δ = 0 → p * E < B * z / 2) ∧
      (w = j ∧ δ = 0 ∧ E < B * z / 2 ∧ B * w < 1 / 2 + u ∨
        j < w ∧ 0 < δ ∧ (B + δ) * w = 1 / 2 + u ∧ (f + D * w) * w = (u + 1 / 2) * (E - B * D * w) ∧
          δ * (v + u) ^ 2 < (w - j) * (v + (B + δ) * j - 1 / 2)) := by
  have hw := hj.trans_le hwj
  -- halving avoids the exceptional value
  have half : ∀ {y m : ℝ}, 0 < y → m * (v - 1) = j → (m - y) * (v - 1) ≠ j := fun hy h h' => by
    have h1 : v - 1 = 0 := by
      refine (mul_eq_zero.1 (show _ * (v - 1) = 0 from ?_)).resolve_left hy.ne'; linear_combination h - h'
    rw [h1, mul_zero] at h; exact hj.ne h
  rcases hwj.lt_or_eq with hlt | rfl
  · obtain ⟨L, hL⟩ : ∃ L, L * w = 1 / 2 + u := ⟨(1 / 2 + u) / w, div_mul_cancel₀ _ hw.ne'⟩
    have hL0 : 0 < L := pos_of_mul_pos_left (by rw [hL]; positivity) hw.le
    have hM : 0 < (w - j) * (v + L * j - 1 / 2) := mul_pos (sub_pos.2 hlt) (by linarith [mul_pos hL0 hj])
    obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ, 0 < δ ∧ δ < L ∧ δ * (v + u) ^ 2 < (w - j) * (v + L * j - 1 / 2) ∧
        (L - δ) * (v - 1) ≠ j := by
      obtain ⟨y, ⟨h1, h2⟩, h0⟩ := (((evp (F := fun y => L - y) L (-1) 0 0 (by intro; ring) (Or.inl hL0)).and
        (evp (F := fun y => (w - j) * (v + L * j - 1 / 2) - y * (v + u) ^ 2) _ (-(v + u) ^ 2) 0 0 (by intro; ring)
          (Or.inl hM))).and self_mem_nhdsWithin).exists
      have h0 : 0 < y := h0
      by_cases h : (L - y) * (v - 1) = j
      · refine ⟨y / 2, by positivity, by linarith, by linarith only [hM, h2], fun h' => ?_⟩
        exact half (y := y / 2) (by positivity) h' (by rw [← h]; ring)
      · exact ⟨y, h0, by linarith, by linarith, h⟩
    have hB := sub_pos.2 h1
    have hx : 0 < (L - δ) * δ * w * z / (4 * p) := by positivity
    have hy : 0 < δ * z := mul_pos hδ hz
    refine ⟨L - δ, δ, (2 * L - δ) * z / (2 * p), (L - δ) * ((2 * L - δ) * z / (2 * p)) * w + (L - δ) * δ * w * z / (4 * p),
      (u + 1 / 2) * ((L - δ) * δ * w * z / (4 * p)) / w - (2 * L - δ) * z / (2 * p) * w, hB, hδ.le,
      div_pos (mul_pos (by linarith) hz) (by positivity), ?_, by linarith, h3, ?_,
      Or.inr ⟨hlt, hδ, by rw [← hL]; ring, by field_simp; ring, by rw [sub_add_cancel]; exact h2⟩⟩
    · rw [show p * ((2 * L - δ) * z / (2 * p)) = (2 * L - δ) * z / 2 by field_simp]; linarith only [hy]
    · rintro (rfl | h)
      · rw [show p * ((L - δ) * ((2 * L - δ) * z / (2 * p)) * w + (L - δ) * δ * w * z / (4 * p)) =
          (L - δ) * z * (L * w) - (L - δ) * z * (δ * w) / 4 by field_simp; ring, hL]
        linarith [mul_pos (mul_pos hB hz) (mul_pos hδ hw)]
      · exact absurd h hδ.ne'
  · obtain ⟨L, hL0, hL, hne⟩ : ∃ L, 0 < L ∧ L * j ≤ p / 16 ∧ L * (v - 1) ≠ j := by
      have h0 : 0 < p / (16 * j) := by positivity
      have h1 : p / (16 * j) * j = p / 16 := by field_simp
      by_cases h : p / (16 * j) * (v - 1) = j
      · refine ⟨p / (16 * j) - p / (16 * j) / 2, by linarith, by linarith only [hp0, h1], half (by positivity) h⟩
      · exact ⟨_, h0, h1.le, h⟩
    have hLz := mul_pos hL0 hz
    have h1 : L * (2 * L * z / p) * j ≤ L * z / 8 := by
      rw [show L * (2 * L * z / p) * j = 2 * (L * z) / p * (L * j) by ring]
      refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq ?_
      field_simp; ring
    refine ⟨L, 0, 2 * L * z / p, L * z / 4, 0, hL0, le_rfl, by positivity, ?_, by linarith, hne,
      fun _ => by nlinarith only [hp1, hLz], Or.inl ⟨rfl, rfl, by linarith, by linarith⟩⟩
    rw [mul_div_cancel₀ _ hp0.ne']; linarith

local macro "poly" : tactic => `(tactic| (intro ε; simp only [dt, wd]; ring))

/-- All sign conditions hold for some view near `e₃`. -/
private theorem exists_view (hu : 0 ≤ u) (hv : 1 ≤ v) (hwj : j ≤ w) (hj : 0 < j) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hz : 0 < z) (hz' : 0 < z') (hoy0 : 0 < oy) (hoyj : oy ≤ j) (hoyw : oy < w)
    (hIT : 0 < u * oy + w * ox) (hJV : 0 < j * (1 - ox) + (v - 1) * oy) (hoz : oz ≠ 0) :
    ∃ ε B L D E f : ℝ,
      Cor ε B L D E f u 0 0 0 p 0 z (-u) w 0 ∧ Cor ε B L D E f u (-u) w 0 0 0 0 v j 0 ∧
      (Cor ε B L D E f u p 0 z 1 0 0 0 0 0 ∧ Cor ε B L D E f u 1 0 0 v j 0 p 0 z ∧
          Cor ε B L D E f u v j 0 (-u) w 0 1 0 0 ∨
        Cor ε B L D E f u p 0 z v j 0 0 0 0 ∧ Tri ε B 1 0 0 0 0 0 p 0 z v j 0 ∧
          Cor ε B L D E f u v j 0 (-u) w 0 p 0 z) ∧
      Tri ε B q 0 (-z') 0 0 0 1 0 0 (-u) w 0 ∧
      (Tri ε B ox oy oz 0 0 0 1 0 0 (-u) w 0 ∨ Tri ε B ox oy oz 1 0 0 v j 0 (-u) w 0) := by
  have hw := hj.trans_le hwj
  obtain ⟨B, δ, D, E, f, hB, hδ, hD, hBD, hE, hne, hEu, hc⟩ := params hu hv hwj hj hp0 hp1 hz
  obtain ⟨L, hL⟩ : ∃ L, L = B + δ := ⟨_, rfl⟩
  have hd : L - B = δ := by rw [hL]; ring
  have hLj : 0 < L * j := mul_pos (by linarith) hj
  have hv1 := sub_nonneg.2 hv
  have hp1' := sub_nonneg.2 hp1
  have hBz := mul_pos hB hz
  have hE0 := sub_pos.2 hE
  have hδu : ∀ y, 0 ≤ y → 0 ≤ δ * (y + u) := fun y hy => mul_nonneg hδ (add_nonneg hy hu)
  have hVj : 0 < j * (v + L * j - 1 / 2) := mul_pos hj (by linarith)
  have hBDj : B * D * j ≤ B * D * w := mul_le_mul_of_nonneg_left hwj (mul_pos hB hD).le
  have cI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Cor ε B L D E f u 0 0 0 p 0 z (-u) w 0 := by
    simp only [Cor, eventually_and]
    refine ⟨evp (p * w) (-(z * w) - B * z * u) 0 0 (by poly) (Or.inl (mul_pos hp0 hw)),
      evp 0 (p * ((L - B) * u)) (B * z / 2 - p * E - z * ((L - B) * u)) (z * E + B * z * f) (by poly) (Or.inr ⟨rfl, ?_⟩),
      evp 0 (u * ((L - B) * u) + w / 2) (w * f - u * E) 0 (by poly) (Or.inr ⟨rfl, Or.inl ?_⟩)⟩
    · rw [hd]
      rcases eq_or_ne (δ * u) 0 with h | h
      · have := hEu (mul_eq_zero.1 h).symm
        exact Or.inr ⟨by rw [h, mul_zero], by rw [h]; linarith⟩
      · exact Or.inl (mul_pos hp0 (lt_of_le_of_ne (mul_nonneg hδ hu) h.symm))
    · rw [hd]; positivity
  have cT : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Cor ε B L D E f u (-u) w 0 0 0 0 v j 0 := by
    simp only [Cor, eventually_and]
    refine ⟨evp (u * j + w * v) 0 0 0 (by poly) (Or.inl (by positivity)),
      evp 0 (w * (1 / 2 + u - L * w)) ((f + D * w) * w - u * (E - B * D * w)) 0 (by poly) (Or.inr ⟨rfl, ?_⟩),
      evp 0 (-((w - j) * (1 / 2 + u - L * w))) ((u + v) * (E - B * D * w) - (w - j) * (f + D * w)) 0 (by poly)
        (Or.inr ⟨rfl, Or.inr ?_⟩)⟩ <;> rw [hL] <;> rcases hc with ⟨rfl, rfl, -, h⟩ | ⟨h1, -, h2, h3, -⟩
    · exact Or.inl (mul_pos hw (by linarith))
    · exact Or.inr ⟨by rw [h2]; ring, by rw [h3]; linarith⟩
    · exact ⟨by ring, by rw [sub_self, zero_mul, sub_zero]; exact mul_pos (by linarith) hE0⟩
    · refine ⟨by rw [h2]; ring, pos_of_mul_pos_left (b := w) ?_ hw.le⟩
      refine lt_of_lt_of_eq (mul_pos hE0 (add_pos (mul_pos hw (show 0 < v - 1 / 2 by linarith))
        (mul_pos hj (show 0 < u + 1 / 2 by linarith)))) ?_
      linear_combination (w - j) * h3
  have eJV : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < wd ε B L D E f u (v - 1) (j - 0) (0 - 0) v j 0 :=
    evp 0 ((v - 1) * ((L - B) * (v + u)) + j * (v + L * j - 1 / 2)) ((v - 1) * (B * D * j - E) - j * (f + D * j)) 0
      (by poly) (Or.inr ⟨rfl, Or.inl (by rw [hd]; linarith [mul_nonneg hv1 (hδu v (by linarith only [hv]))])⟩)
  have eVT : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < wd ε B L D E f u (-u - v) (w - j) (0 - 0) v j 0 := by
    refine evp 0 ((w - j) * (v + L * j - 1 / 2) - (L - B) * (v + u) ^ 2) ((u + v) * (E - B * D * j) - (w - j) * (f + D * j)) 0
      (by poly) (Or.inr ⟨rfl, ?_⟩)
    rw [hd, hL]
    rcases hc with ⟨rfl, rfl, -⟩ | ⟨-, -, -, -, h⟩
    · exact Or.inr ⟨by ring, by rw [sub_self, zero_mul, sub_zero]; exact mul_pos (by linarith) hE0⟩
    · exact Or.inl (sub_pos.2 h)
  have eIF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < wd ε B L D E f u (p - 0) (0 - 0) (z - 0) p 0 z :=
    evp 0 (p * ((L - B) * (p + u)) + z * (p * D - B * z)) (-p * E + B * z * (1 / 2 - p) - z * ((L - B) * (p + u) + D * z))
      (z * E + B * z * f) (by poly)
      (Or.inr ⟨rfl, Or.inl (by rw [hd]; linarith [mul_nonneg hp0.le (hδu p hp0.le), mul_pos hz (sub_pos.2 hBD)])⟩)
  have cFJV : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Cor ε B L D E f u p 0 z 1 0 0 0 0 0 ∧ Cor ε B L D E f u 1 0 0 v j 0 p 0 z ∧ Cor ε B L D E f u v j 0 (-u) w 0 1 0 0) ∨
      (Cor ε B L D E f u p 0 z v j 0 0 0 0 ∧ Tri ε B 1 0 0 0 0 0 p 0 z v j 0 ∧ Cor ε B L D E f u v j 0 (-u) w 0 p 0 z) := by
    have hT : 0 < (u + 1) * j + (v - 1) * w := by positivity
    by_cases h : p < 1 ∨ B * (v - 1) < j
    · refine Eventually.mono ?_ fun ε => Or.inl
      simp only [Cor, eventually_and]
      refine ⟨⟨evp 0 (B * z) 0 0 (by poly) (Or.inr ⟨rfl, Or.inl hBz⟩),
          evp 0 ((1 - p) * ((L - B) * (p + u) + D * z) + B * z * z)
            (-(1 - p) * E + z * ((L - B) * (p + u) + D * z) - B * z * (1 / 2 - p)) (-z * E - B * z * f) (by poly)
            (Or.inr ⟨rfl, Or.inl ?_⟩), eIF⟩,
        ⟨evp (j * (1 - p)) (z * (j - B * (v - 1))) 0 0 (by poly) ?_,
          evp 0 ((v - 1) * ((L - B) * (1 + u)) + j / 2) (-(v - 1) * E - j * f) 0 (by poly) (Or.inr ⟨rfl, Or.inl ?_⟩),
          evp 0 ((1 - p) * ((L - B) * (1 + u))) (z * ((L - B) * (1 + u)) - (1 - p) * E + B * z / 2) (-z * E - B * z * f)
            (by poly) (Or.inr ⟨rfl, ?_⟩)⟩,
        evp _ 0 0 0 (by poly) (Or.inl hT), eVT, eJV⟩
      · rw [hd]
        linarith [mul_nonneg hp1' (add_nonneg (hδu p hp0.le) (mul_pos hD hz).le), mul_pos hBz hz]
      · rcases hp1.lt_or_eq with h1 | rfl
        · exact Or.inl (mul_pos hj (sub_pos.2 h1))
        · exact Or.inr ⟨by ring, Or.inl (mul_pos hz (sub_pos.2 (h.resolve_left (lt_irrefl _))))⟩
      · rw [hd]; linarith [mul_nonneg hv1 (hδu 1 zero_le_one)]
      · rw [hd]
        have h1 := hδu 1 zero_le_one
        rcases hp1.lt_or_eq with hp | rfl
        · rcases hc with ⟨-, rfl, h2, -⟩ | ⟨-, h2, -⟩
          · refine Or.inr ⟨by ring, ?_⟩
            have : 0 < E := (mul_pos (mul_pos hB hD) hw).trans hE
            linarith [mul_pos hp0 this]
          · exact Or.inl (mul_pos (sub_pos.2 hp) (mul_pos h2 (by linarith)))
        · exact Or.inr ⟨by ring, by linarith [mul_nonneg hz.le h1]⟩
    · push Not at h
      obtain rfl : p = 1 := le_antisymm hp1 h.1
      have hBv := lt_of_le_of_ne h.2 hne.symm
      refine Eventually.mono ?_ fun ε => Or.inr
      simp only [Cor, Tri, eventually_and]
      have e0 : 0 < j ∨ j = 0 ∧ (0 < B * z * v - z * j ∨ B * z * v - z * j = 0 ∧ (0 : ℝ) < 0) := Or.inl hj
      refine ⟨⟨evp j (B * z * v - z * j) 0 0 (by poly) e0,
          evp (j * z) ((v - 1) * ((L - B) * (1 + u) + D * z) + j / 2 + B * z ^ 2)
            (-(v - 1) * E + z * ((L - B) * (1 + u) + D * z) - j * f + B * z / 2) (-z * E - B * z * f) (by poly)
            (Or.inl (mul_pos hj hz)), eIF⟩,
        ⟨evp j (B * z * v - z * j) 0 0 (by poly) e0, evp 0 (B * z) 0 0 (by poly) (Or.inr ⟨rfl, Or.inl hBz⟩),
          evp 0 (z * (B * (v - 1) - j)) 0 0 (by poly) (Or.inr ⟨rfl, Or.inl (mul_pos hz (sub_pos.2 hBv))⟩),
          evp j 0 0 0 (by poly) (Or.inl hj)⟩,
        evp _ (((u + v) * B + (w - j)) * z) 0 0 (by poly) (Or.inl hT), eVT,
        evp 0 ((v - 1) * ((L - B) * (v + u)) + j * (v + L * j - 1 / 2))
          ((v - 1) * (B * D * j - E) + z * ((L - B) * (v + u)) - j * (f + D * j) + B * z * (v - 1 / 2 + L * j))
          (z * (B * D * j - E) - B * z * (f + D * j)) (by poly)
          (Or.inr ⟨rfl, Or.inl (by rw [hd]; linarith [mul_nonneg hv1 (hδu v (by linarith only [hv]))])⟩)⟩
  have cG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tri ε B q 0 (-z') 0 0 0 1 0 0 (-u) w 0 := by
    simp only [Tri, eventually_and]
    refine ⟨evp w 0 0 0 (by poly) (Or.inl hw), evp 0 (B * z') 0 0 (by poly) (Or.inr ⟨rfl, Or.inl (mul_pos hB hz')⟩),
      evp (w * (1 - q)) (-z' * (w + B * (u + 1))) 0 0 (by poly) (Or.inl (mul_pos hw (sub_pos.2 hq1))),
      evp (w * q) (z' * (w + u * B)) 0 0 (by poly) ?_⟩
    rcases hq0.lt_or_eq with h | rfl
    · exact Or.inl (mul_pos hw h)
    · exact Or.inr ⟨mul_zero _, Or.inl (by positivity)⟩
  have cO : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Tri ε B ox oy oz 0 0 0 1 0 0 (-u) w 0 ∨ Tri ε B ox oy oz 1 0 0 v j 0 (-u) w 0 := by
    obtain ⟨S, hS⟩ : ∃ S, S = w * (1 - ox) - (u + 1) * oy := ⟨_, rfl⟩
    have hR : 0 < w + (u + 1) * B := by positivity
    by_cases h : 0 < S ∨ S = 0 ∧ 0 < oz
    · refine Eventually.mono ?_ fun ε => Or.inl
      simp only [Tri, eventually_and]
      exact ⟨evp w 0 0 0 (by poly) (Or.inl hw), evp oy (-B * oz) 0 0 (by poly) (Or.inl hoy0),
        evp S (oz * (w + (u + 1) * B)) 0 0 (by rw [hS]; poly) (h.imp_right fun h => ⟨h.1, Or.inl (mul_pos h.2 hR)⟩),
        evp (u * oy + w * ox) (-oz * (w + u * B)) 0 0 (by poly) (Or.inl hIT)⟩
    · refine Eventually.mono ?_ fun ε => Or.inr
      have hv' : 0 < v - ox := pos_of_mul_pos_right (a := j) (by linarith [mul_nonneg hv1 (sub_nonneg.2 hoyj)]) hj.le
      have h2 : 0 < (u + v) * (j - oy) + (w - j) * (v - ox) := by
        rcases hoyj.lt_or_eq with h | rfl
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.2 h)) (mul_nonneg (sub_nonneg.2 hwj) hv'.le)
        · rw [sub_self, mul_zero, zero_add]; exact mul_pos (sub_pos.2 hoyw) hv'
      simp only [Tri, eventually_and]
      refine ⟨evp ((v - 1) * w + (u + 1) * j) 0 0 0 (by poly) (Or.inl (by positivity)),
        evp _ (oz * (j - (v - 1) * B)) 0 0 (by poly) (Or.inl hJV), evp _ (oz * ((u + v) * B + (w - j))) 0 0 (by poly) (Or.inl h2),
        evp (-S) (-oz * (w + (u + 1) * B)) 0 0 (by rw [hS]; poly) ?_⟩
      push Not at h
      rcases h.1.lt_or_eq with h1 | h1
      · exact Or.inl (neg_pos.2 h1)
      · exact Or.inr ⟨by rw [h1, neg_zero], Or.inl (mul_pos (neg_pos.2 (lt_of_le_of_ne (h.2 h1) hoz)) hR)⟩
  obtain ⟨ε, h⟩ := (cI.and (cT.and (cFJV.and (cG.and cO)))).exists
  exact ⟨ε, B, L, D, E, f, h⟩

/-! ### The motion -/

/-- The point with the coordinates `(r, l, d)`. -/
def fp (o e₁ e₂ e₃ : ℝ³) (r l d : ℝ) : ℝ³ := o + (r • e₁ + l • e₂ + d • e₃)

theorem hasInwardMotion_of_coplanar {o e₁ e₂ e₃ : ℝ³} {G : ℝ} (hG : 0 < G)
    (h11 : ⟪e₁, e₁⟫ = G) (h22 : ⟪e₂, e₂⟫ = G) (h33 : ⟪e₃, e₃⟫ = G) (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0)
    (h23 : ⟪e₂, e₃⟫ = 0) (hdet : det3 e₁ e₂ e₃ ≠ 0)
    (hu : 0 ≤ u) (hv : 1 ≤ v) (hwj : j ≤ w) (hj : 0 < j) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hz : 0 < z) (hz' : 0 < z') (hoy0 : 0 < oy) (hoyj : oy ≤ j) (hoyw : oy < w)
    (hIT : 0 < u * oy + w * ox) (hJV : 0 < j * (1 - ox) + (v - 1) * oy) (hoz : oz ≠ 0) :
    HasInwardMotion {fp o e₁ e₂ e₃ 0 0 0, fp o e₁ e₂ e₃ 1 0 0, fp o e₁ e₂ e₃ v j 0, fp o e₁ e₂ e₃ (-u) w 0,
      fp o e₁ e₂ e₃ p 0 z, fp o e₁ e₂ e₃ q 0 (-z'), fp o e₁ e₂ e₃ ox oy oz} := by
  obtain ⟨ε, B, L, D, E, f, cI, cT, cF, cG, cO⟩ :=
    exists_view hu hv hwj hj hp0 hp1 hq0 hq1 hz hz' hoy0 hoyj hoyw hIT hJV hoz
  set S : Finset ℝ³ := {fp o e₁ e₂ e₃ 0 0 0, fp o e₁ e₂ e₃ 1 0 0, fp o e₁ e₂ e₃ v j 0, fp o e₁ e₂ e₃ (-u) w 0,
    fp o e₁ e₂ e₃ p 0 z, fp o e₁ e₂ e₃ q 0 (-z'), fp o e₁ e₂ e₃ ox oy oz} with hS
  have hσ : 0 < det3 e₁ e₂ e₃ * det3 e₁ e₂ e₃ := mul_self_pos.2 hdet
  set n : ℝ³ := det3 e₁ e₂ e₃ • (ε • e₁ + (ε * B) • e₂ + e₃) with hn
  set ω : ℝ³ := (1 / G) • (cross e₁ e₃ + (ε * L) • cross e₁ e₂ + (ε * D) • cross e₃ e₂) with hω
  set τ : ℝ³ := (ε / 2 + ε ^ 2 * f) • e₁ + (ε * ((L - B) * u) - ε ^ 2 * E) • e₂ - cross ω o with hτ
  have hd : ∀ a b c a' b' c' : ℝ, det3 (a • e₁ + b • e₂ + c • e₃) (a' • e₁ + b' • e₂ + c' • e₃) n =
      det3 e₁ e₂ e₃ * det3 e₁ e₂ e₃ * dt ε B a b c a' b' c' := by
    intro a b c a' b' c'
    rw [hn, show det3 (a • e₁ + b • e₂ + c • e₃) (a' • e₁ + b' • e₂ + c' • e₃) (det3 e₁ e₂ e₃ • (ε • e₁ + (ε * B) • e₂ + e₃)) =
      det3 e₁ e₂ e₃ * det3 (a • e₁ + b • e₂ + c • e₃) (a' • e₁ + b' • e₂ + c' • e₃) (ε • e₁ + (ε * B) • e₂ + e₃) from
      real_inner_smul_right _ _ _, mul_assoc]
    congr 1
    simp only [det3_expand, dt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have sub : ∀ r l d r' l' d' : ℝ, fp o e₁ e₂ e₃ r l d - fp o e₁ e₂ e₃ r' l' d' =
      (r - r') • e₁ + (l - l') • e₂ + (d - d') • e₃ := by intros; unfold fp; module
  have vel : ∀ r l d : ℝ, cross ω (fp o e₁ e₂ e₃ r l d) + τ =
      (-d + ε * (1 / 2 - L * l) + ε ^ 2 * f) • e₁ + (ε * (L * r + (L - B) * u + D * d) - ε ^ 2 * E) • e₂ +
        (r - ε * D * l) • e₃ := by
    intro r l d
    have h : cross ω (fp o e₁ e₂ e₃ r l d) = cross ω o + cross ω (r • e₁ + l • e₂ + d • e₃) := by
      unfold fp; ext i; fin_cases i <;> simp [cross] <;> ring
    have k1 : ⟪e₁, r • e₁ + l • e₂ + d • e₃⟫ = G * r := by
      simp only [inner_add_right, real_inner_smul_right, h11, h12, h13]; ring
    have k2 : ⟪e₂, r • e₁ + l • e₂ + d • e₃⟫ = G * l := by
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₂, h22, h12, h23]; ring
    have k3 : ⟪e₃, r • e₁ + l • e₂ + d • e₃⟫ = G * d := by
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm e₁ e₃, real_inner_comm e₂ e₃, h33, h13, h23]; ring
    have e : cross ω (r • e₁ + l • e₂ + d • e₃) =
        (-d - ε * L * l) • e₁ + (ε * L * r + ε * D * d) • e₂ + (r - ε * D * l) • e₃ := by
      rw [hω, NeedleMotion.cross_comb, cross_cross_eq, cross_cross_eq, cross_cross_eq, k1, k2, k3]
      match_scalars <;> field_simp <;> ring
    rw [h, hτ, e]; module
  have corner : ∀ {r l d r₁ l₁ d₁ r₀ l₀ d₀ : ℝ}, fp o e₁ e₂ e₃ r₀ l₀ d₀ ∈ S → fp o e₁ e₂ e₃ r₁ l₁ d₁ ∈ S →
      Cor ε B L D E f u r l d r₁ l₁ d₁ r₀ l₀ d₀ → TiltCert S n ω τ (fp o e₁ e₂ e₃ r l d) := by
    intro r l d r₁ l₁ d₁ r₀ l₀ d₀ m0 m1 ⟨c1, c2, c3⟩
    refine Or.inl ⟨_, m0, _, m1, ?_, ?_, ?_⟩
    · rw [sub, sub, hd]; exact mul_pos hσ c1
    · rw [sub, vel, hd]; refine mul_pos hσ (lt_of_lt_of_eq c2 ?_); simp only [dt, wd]; ring
    · rw [sub, vel, hd]; refine mul_pos hσ (lt_of_lt_of_eq c3 ?_); simp only [dt, wd]; ring
  have tri : ∀ {r l d r₀ l₀ d₀ r₁ l₁ d₁ r₂ l₂ d₂ : ℝ}, fp o e₁ e₂ e₃ r₀ l₀ d₀ ∈ S → fp o e₁ e₂ e₃ r₁ l₁ d₁ ∈ S →
      fp o e₁ e₂ e₃ r₂ l₂ d₂ ∈ S → Tri ε B r l d r₀ l₀ d₀ r₁ l₁ d₁ r₂ l₂ d₂ → TiltCert S n ω τ (fp o e₁ e₂ e₃ r l d) := by
    intro r l d r₀ l₀ d₀ r₁ l₁ d₁ r₂ l₂ d₂ m0 m1 m2 ⟨c1, c2, c3, c4⟩
    refine Or.inr ⟨_, m0, _, m1, _, m2, ?_, ?_, ?_, ?_⟩ <;> rw [sub, sub, hd]
    exacts [mul_pos hσ c1, mul_pos hσ c2, mul_pos hσ c3, mul_pos hσ c4]
  have hn0 : n ≠ 0 := fun h => by
    have h1 := hd 1 0 0 0 1 0
    rw [h, show dt ε B 1 0 0 0 1 0 = 1 by unfold dt; ring, mul_one] at h1
    exact hσ.ne (by rw [← h1]; simp [det3])
  obtain ⟨mI, mJ, mV, mT, mF, mG, mO⟩ : fp o e₁ e₂ e₃ 0 0 0 ∈ S ∧ fp o e₁ e₂ e₃ 1 0 0 ∈ S ∧ fp o e₁ e₂ e₃ v j 0 ∈ S ∧
      fp o e₁ e₂ e₃ (-u) w 0 ∈ S ∧ fp o e₁ e₂ e₃ p 0 z ∈ S ∧ fp o e₁ e₂ e₃ q 0 (-z') ∈ S ∧ fp o e₁ e₂ e₃ ox oy oz ∈ S := by
    simp [hS]
  refine hasInwardMotion_of_tiltCert _ n hn0 ω τ fun y hy => ?_
  simp only [hS, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact corner mT mF cI
  · exact cF.elim (fun c => corner mF mV c.2.1) fun c => tri mI mF mV c.2.1
  · exact cF.elim (fun c => corner mJ mT c.2.2) fun c => corner mF mT c.2.2
  · exact corner mV mI cT
  · exact cF.elim (fun c => corner mI mJ c.1) fun c => corner mI mV c.1
  · exact tri mI mJ mT cG
  · exact cO.elim (tri mI mJ mT) (tri mJ mV mT)

end Minimality.H29.TieMotion
