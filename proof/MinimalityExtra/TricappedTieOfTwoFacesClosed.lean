module

public import MinimalityExtra.TricappedTieOfTwoFacesRemains
public import MinimalityExtra.TouchingChords
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# A tie of two faces: the case of three right angles, and the conclusion

The solid is a tetrahedron `x 0 … x 3` with three caps, such that the faces `035` and `124` are parallel. With `w = x 4 - x 0`, `u = x 1 - x 4`, `v = x 2 - x 4` and `x 3 - x 0 = a • u + b • v`:
Let `w` be at right angles to `u` and `v`, let the triangle `124` have acute angles at `1` and `2`, and let the edge `03` not be at right angles to the edge `12`. Then the solid is locally Rupert.
The motion is that of `TouchingChords.of_chords`, seen along a line parallel to both faces, with the corner `6` hidden.

A solid that is left by `TricappedTieOfTwoFacesRemains` satisfies these hypotheses. The end of the file proves `TricappedWithTwoParallelFacesLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open MinimalityExtra MinimalityExtra.TouchingChords Minimality.TricappedInterval

private theorem expand (u v w m : ℝ³) : ⟪cross u v, w⟫ • m = ⟪m, u⟫ • cross v w + ⟪m, v⟫ • cross w u + ⟪m, w⟫ • cross u v := by
  ext i
  fin_cases i <;> simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

private theorem eq_zero_of_basis {u v w m : ℝ³} (h : ⟪cross u v, w⟫ ≠ 0) (mu : ⟪m, u⟫ = 0) (mv : ⟪m, v⟫ = 0) (mw : ⟪m, w⟫ = 0) : m = 0 := by
  have := expand u v w m
  rw [mu, mv, mw] at this
  simp only [zero_smul, add_zero] at this
  exact (smul_eq_zero.1 this).resolve_left h

private theorem cross_cross_self (w d : ℝ³) : cross w (cross d w) = ⟪w, w⟫ • d - ⟪w, d⟫ • w := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  ext i
  fin_cases i <;> simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The solid at a chosen view. The screen coordinate of `o + α • u + β • v + γ • w` is `α + s * β`, and `δ • (v - s • u)` measures the depth.
`o + w + z` is the right end of the face `124`. The point `x₅` is in the plane of `035` over that chord, and `x₆` is between the two planes and strictly inside the shadow. -/
private theorem of_view {x₅ x₆ o u v w z : ℝ³} {a b s ρ δ p₅ q₅ p₆ q₆ k : ℝ} (hκ : ⟪cross u v, w⟫ ≠ 0) (wu : ⟪w, u⟫ = 0) (wv : ⟪w, v⟫ = 0)
    (s0 : 0 < s) (hab : 0 < a + s * b) (hz : z = u ∧ ρ = 1 ∨ z = v ∧ ρ = s) (ρ1 : 1 ≤ ρ) (ρs : s ≤ ρ)
    (Dz : 0 < δ * ⟪v - s • u, z⟫) (D3 : 0 < δ * ⟪v - s • u, a • u + b • v⟫)
    (e5 : x₅ = o + p₅ • u + q₅ • v) (l50 : 0 ≤ p₅ + s * q₅) (l51 : p₅ + s * q₅ ≤ a + s * b)
    (e6 : x₆ = o + p₆ • u + q₆ • v + k • w) (k0 : 0 < k) (k1 : k < 1) (l60 : 0 < p₆ + s * q₆) (l61 : p₆ + s * q₆ < (1 - k) * (a + s * b) + k * ρ) :
    IsLocallyRupert ({o, o + (a • u + b • v), x₅} ∪ {o + w + u, o + w + v, o + w} ∪ {x₆}) := by
  set κ := ⟪cross u v, w⟫ with hκdef
  set d0 := δ • (v - s • u) with hd0
  have δ0 : δ ≠ 0 := by rintro rfl; simp at Dz
  set ε := δ * κ with hε
  have ε0 : ε ≠ 0 := mul_ne_zero δ0 hκ
  have wne : w ≠ 0 := by rintro rfl; exact hκ (by rw [hκdef]; simp)
  have hZ : 0 < ⟪w, w⟫ := real_inner_self_pos.2 wne
  have wd : ⟪w, d0⟫ = 0 := by rw [hd0, real_inner_smul_right, inner_sub_right, real_inner_smul_right, wu, wv]; ring
  set n := ε • w with hn
  set l := ε • cross d0 w with hl
  have lw : ⟪l, w⟫ = 0 := by rw [hl, real_inner_smul_left, inner_cross_right, mul_zero]
  have lu : ⟪l, u⟫ = ε * ε := by
    have : ⟪cross d0 w, u⟫ = δ * κ := by
      rw [hd0, hκdef]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hl, real_inner_smul_left, this]
  have lv : ⟪l, v⟫ = s * (ε * ε) := by
    have : ⟪cross d0 w, v⟫ = s * (δ * κ) := by
      rw [hd0, hκdef]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hl, real_inner_smul_left, this, hε]; ring
  have hE : 0 < ε * ε := mul_self_pos.2 ε0
  have hd : MinimalityExtra.cross n l = (ε * ε * ⟪w, w⟫) • d0 := by
    have : MinimalityExtra.cross n l = (ε * ε) • cross w (cross d0 w) := by
      ext i
      fin_cases i <;> simp [hn, hl, cross, MinimalityExtra.cross] <;> ring
    rw [this, cross_cross_self, wd, zero_smul, sub_zero, smul_smul]
  have hC : 0 < ε * ε * ⟪w, w⟫ := mul_pos hE hZ
  -- the screen coordinate
  have Lp : ∀ α β γ : ℝ, ⟪l, o + α • u + β • v + γ • w⟫ = ⟪l, o⟫ + (ε * ε) * (α + s * β) := fun α β γ => by
    simp only [inner_add_right, real_inner_smul_right, lu, lv, lw]; ring
  have Lo : ⟪l, o⟫ = ⟪l, o⟫ + (ε * ε) * 0 := by ring
  have L3 : ⟪l, o + (a • u + b • v)⟫ = ⟪l, o⟫ + (ε * ε) * (a + s * b) := by
    simp only [inner_add_right, real_inner_smul_right, lu, lv]; ring
  have L5 : ⟪l, x₅⟫ = ⟪l, o⟫ + (ε * ε) * (p₅ + s * q₅) := by
    rw [e5]; simp only [inner_add_right, real_inner_smul_right, lu, lv]; ring
  have L1 : ⟪l, o + w + u⟫ = ⟪l, o⟫ + (ε * ε) * 1 := by rw [inner_add_right, inner_add_right, lw, lu]; ring
  have L2 : ⟪l, o + w + v⟫ = ⟪l, o⟫ + (ε * ε) * s := by rw [inner_add_right, inner_add_right, lw, lv]; ring
  have L4 : ⟪l, o + w⟫ = ⟪l, o⟫ + (ε * ε) * 0 := by rw [inner_add_right, lw]; ring
  have Lz : ⟪l, o + w + z⟫ = ⟪l, o⟫ + (ε * ε) * ρ := by
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [L1, L2]
  have mono : ∀ {i j : ℝ}, i ≤ j → ⟪l, o⟫ + (ε * ε) * i ≤ ⟪l, o⟫ + (ε * ε) * j := fun h => by
    have := mul_le_mul_of_nonneg_left h hE.le; linarith
  have smono : ∀ {i j : ℝ}, i < j → ⟪l, o⟫ + (ε * ε) * i < ⟪l, o⟫ + (ε * ε) * j := fun h => by
    have := mul_lt_mul_of_pos_left h hE; linarith
  -- the depth
  have dw : ⟪d0, w⟫ = 0 := by rw [real_inner_comm, wd]
  have dep : ∀ y : ℝ³, ⟪MinimalityExtra.cross n l, o + y⟫ = ⟪MinimalityExtra.cross n l, o⟫ + (ε * ε * ⟪w, w⟫) * ⟪d0, y⟫ := fun y => by
    rw [inner_add_right, hd]; simp only [real_inner_smul_left]
  have d3 : 0 < ⟪d0, a • u + b • v⟫ := by rw [hd0, real_inner_smul_left]; exact D3
  have dz : 0 < ⟪d0, w + z⟫ := by rw [inner_add_right, dw, zero_add, hd0, real_inner_smul_left]; exact Dz
  set μ := min ⟪d0, a • u + b • v⟫ ⟪d0, w + z⟫ with hμ
  have μ0 : 0 < μ := lt_min d3 dz
  have dlt : ∀ y : ℝ³, μ ≤ ⟪d0, y⟫ → ⟪MinimalityExtra.cross n l, o⟫ + (ε * ε * ⟪w, w⟫) * (μ / 2) < ⟪MinimalityExtra.cross n l, o + y⟫ := fun y h => by
    rw [dep]; have := mul_lt_mul_of_pos_left (show μ / 2 < ⟪d0, y⟫ by linarith) hC; linarith
  have hr : o + w + z ∈ ({o + w + u, o + w + v, o + w} : Finset ℝ³) := by
    rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have H : Chords {o, o + (a • u + b • v), x₅} {o + w + u, o + w + v, o + w} n l (o + (a • u + b • v)) o (o + w + z) (o + w)
      ⟪n, o⟫ (⟪n, o⟫ + ε * ⟪w, w⟫) (⟪MinimalityExtra.cross n l, o⟫ + (ε * ε * ⟪w, w⟫) * (μ / 2)) := by
    have nu : ⟪n, u⟫ = 0 := by rw [hn, real_inner_smul_left, wu, mul_zero]
    have nv : ⟪n, v⟫ = 0 := by rw [hn, real_inner_smul_left, wv, mul_zero]
    have nw : ⟪n, w⟫ = ε * ⟪w, w⟫ := by rw [hn, real_inner_smul_left]
    refine ⟨?_, ?_, ?_, ?_, ?_, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simpa using hr),
      subset_convexHull ℝ _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · rfl
      · simp only [inner_add_right, real_inner_smul_right, nu, nv]; ring
      · rw [e5]; simp only [inner_add_right, real_inner_smul_right, nu, nv]; ring
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp only [inner_add_right, nu, nv, nw, add_zero]
    · rw [hn, hl, real_inner_smul_left, real_inner_smul_right, real_inner_comm, inner_cross_right, mul_zero, mul_zero]
    · rw [L3]; conv_lhs => rw [Lo]
      exact smono hab
    · rw [L4, Lz]; exact smono (by linarith)
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rw [L3]
      rcases hy with rfl | rfl | rfl
      · exact ⟨le_rfl, by conv_lhs => rw [Lo]
                          exact mono hab.le⟩
      · rw [L3]; exact ⟨by conv_lhs => rw [Lo]
                           exact mono hab.le, le_rfl⟩
      · rw [L5]; exact ⟨by conv_lhs => rw [Lo]
                           exact mono l50, mono l51⟩
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rw [L4, Lz]
      rcases hy with rfl | rfl | rfl
      · rw [L1]; exact ⟨mono zero_le_one, mono ρ1⟩
      · rw [L2]; exact ⟨mono s0.le, mono ρs⟩
      · rw [L4]; exact ⟨le_rfl, mono (by linarith)⟩
    · exact dlt _ (min_le_left _ _)
    · rw [add_assoc]; exact dlt _ (min_le_right _ _)
    · have := mul_pos hC (half_pos μ0); linarith
    · rw [dep, dw, mul_zero, add_zero]; have := mul_pos hC (half_pos μ0); linarith
  -- the plane through `0`, `3`, `4`
  obtain ⟨σ, σ0, σz⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ σ * ⟪cross w (a • u + b • v), z⟫ ≤ 0 := by
    rcases le_total ⟪cross w (a • u + b • v), z⟫ 0 with h | h
    · exact ⟨1, one_ne_zero, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set m := σ • cross w (a • u + b • v) with hm
  have mw : ⟪m, w⟫ = 0 := by rw [hm, real_inner_smul_left, inner_cross_left, mul_zero]
  have m3 : ⟪m, a • u + b • v⟫ = 0 := by rw [hm, real_inner_smul_left, inner_cross_right, mul_zero]
  have mz : ⟪m, z⟫ ≤ 0 := by rw [hm, real_inner_smul_left]; exact σz
  have m0 : m ≠ 0 := by
    intro h0
    have hu : ⟪m, u⟫ = -σ * b * κ := by rw [hm, hκdef]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have hv : ⟪m, v⟫ = σ * a * κ := by rw [hm, hκdef]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [h0, inner_zero_left] at hu hv
    have b0 : b = 0 := by
      have := mul_eq_zero.1 hu.symm
      rcases this with h | h
      · exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 σ0)
      · exact absurd h hκ
    have a0 : a = 0 := by
      rcases mul_eq_zero.1 hv.symm with h | h
      · exact (mul_eq_zero.1 h).resolve_left σ0
      · exact absurd h hκ
    rw [a0, b0] at hab; simp at hab
  refine TouchingChords.of_chords (c := ⟪m, o⟫) (m := m) ?_ H ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := mul_ne_zero ε0 hZ.ne'
    intro h; exact this (by linarith)
  · rw [hn, real_inner_smul_right, mw, mul_zero]
  · rw [inner_add_right, m3, add_zero]
  · exact le_rfl
  · rw [inner_add_right, inner_add_right, mw]; linarith
  · rw [inner_add_right, mw, add_zero]
  · by_contra hc
    push Not at hc
    have h1 := hc (o + w + u) (by simp)
    have h2 := hc (o + w + v) (by simp)
    rw [inner_add_right, inner_add_right, mw] at h1 h2
    exact m0 (eq_zero_of_basis hκ (by linarith) (by linarith) mw)
  · intro y hy m' m'0 hm'
    rw [mem_singleton] at hy
    subst hy
    have hv' : ⟪m', v⟫ = s * ⟪m', u⟫ := by
      rw [hd, hd0, smul_smul, real_inner_smul_right, inner_sub_right, real_inner_smul_right] at hm'
      have := (mul_eq_zero.1 hm').resolve_left (mul_ne_zero hC.ne' δ0)
      linarith
    by_contra hc
    push Not at hc
    set D := (1 - k) * (a + s * b) + k * ρ with hDdef
    have D0 : 0 < D := lt_trans l60 l61
    set g := (p₆ + s * q₆) / D with hg
    have g0 : 0 < g := div_pos l60 D0
    have g1 : g < 1 := (div_lt_one D0).2 l61
    have gD : g * D = p₆ + s * q₆ := div_mul_cancel₀ _ D0.ne'
    have c0 := hc o (by simp)
    have c3 := hc (o + (a • u + b • v)) (by simp)
    have cr := hc (o + w + z) (mem_union_right _ hr)
    have c4 := hc (o + w) (by simp)
    have key : ⟪m', y⟫ = (1 - k) * (1 - g) * ⟪m', o⟫ + (1 - k) * g * ⟪m', o + (a • u + b • v)⟫ + k * g * ⟪m', o + w + z⟫ +
        k * (1 - g) * ⟪m', o + w⟫ := by
      have hzz : ⟪m', z⟫ = ρ * ⟪m', u⟫ := by
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [(one_mul _).symm, hv']
      rw [e6]
      simp only [inner_add_right, real_inner_smul_right, hzz, hv']
      rw [hDdef] at gD
      linear_combination (-⟪m', u⟫) * gD
    have w1 : 0 < (1 - k) * (1 - g) := mul_pos (sub_pos.2 k1) (sub_pos.2 g1)
    have w2 : 0 < (1 - k) * g := mul_pos (sub_pos.2 k1) g0
    have w3 : 0 < k * g := mul_pos k0 g0
    have w4 : 0 < k * (1 - g) := mul_pos k0 (sub_pos.2 g1)
    have eqs : ∀ {t1 t2 t3 t4 Y : ℝ}, t1 ≤ Y → t2 ≤ Y → t3 ≤ Y → t4 ≤ Y →
        Y = (1 - k) * (1 - g) * t1 + (1 - k) * g * t2 + k * g * t3 + k * (1 - g) * t4 → t1 = Y ∧ t2 = Y ∧ t3 = Y ∧ t4 = Y := by
      intro t1 t2 t3 t4 Y h1 h2 h3 h4 e
      have p1 := mul_nonneg w1.le (sub_nonneg.2 h1)
      have p2 := mul_nonneg w2.le (sub_nonneg.2 h2)
      have p3 := mul_nonneg w3.le (sub_nonneg.2 h3)
      have p4 := mul_nonneg w4.le (sub_nonneg.2 h4)
      have S : (1 - k) * (1 - g) * (Y - t1) + (1 - k) * g * (Y - t2) + k * g * (Y - t3) + k * (1 - g) * (Y - t4) = 0 := by
        linear_combination e
      have f : ∀ {c t : ℝ}, 0 < c → c * (Y - t) = 0 → t = Y := fun hc h => by
        have := (mul_eq_zero.1 h).resolve_left hc.ne'; linarith
      exact ⟨f w1 (by linarith), f w2 (by linarith), f w3 (by linarith), f w4 (by linarith)⟩
    obtain ⟨q0, q3, qr, q4⟩ := eqs c0 c3 cr c4 key
    have mw' : ⟪m', w⟫ = 0 := by rw [inner_add_right] at q4; linarith
    have m3' : ⟪m', a • u + b • v⟫ = 0 := by rw [inner_add_right] at q3; linarith
    have mz' : ⟪m', z⟫ = 0 := by rw [inner_add_right, inner_add_right, mw'] at qr; linarith
    have mu' : ⟪m', u⟫ = 0 := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact mz'
      · rw [hv'] at mz'; exact (mul_eq_zero.1 mz').resolve_left s0.ne'
    exact m'0 (eq_zero_of_basis hκ mu' (by rw [hv', mu', mul_zero]) mw')

/-- **The general statement in coordinates.** `x₁ = o + w + u`, `x₂ = o + w + v`, `x₃ = o + a • u + b • v`, `x₄ = o + w`, and `x₅`, `x₆` are the caps with `b₁₂ = d₁ = d`, `b₁₃ = h`, `d₂ = e`, `b₂₁ = c`, `b₂₃ = f`. -/
private theorem of_coords {o u v w : ℝ³} {a b d h e c f : ℝ} (hκ : ⟪cross u v, w⟫ ≠ 0) (wu : ⟪w, u⟫ = 0) (wv : ⟪w, v⟫ = 0)
    (acute1 : ⟪u, v⟫ < ⟪u, u⟫) (acute2 : ⟪u, v⟫ < ⟪v, v⟫) (low : ⟪a • u + b • v, v - u⟫ ≠ 0)
    (ab : 0 < a + b) (h0 : 0 < h) (f0 : 0 ≤ f) (ec : e < c) :
    IsLocallyRupert ({o, o + (a • u + b • v), o + ((h * a - d) / (1 + h)) • u + ((h * b + d) / (1 + h)) • v} ∪ {o + w + u, o + w + v, o + w} ∪
      {o + ((c + f * a) / (1 + (c - e) + f)) • u + ((f * b - e) / (1 + (c - e) + f)) • v + ((c - e) / (1 + (c - e) + f)) • w}) := by
  have N0 : 0 < 1 + (c - e) + f := by linarith
  have H0 : 0 < 1 + h := by linarith
  have ev : ∀ {φ : ℝ → ℝ}, Continuous φ → 0 < φ 1 → ∀ᶠ s in 𝓝 (1 : ℝ), 0 < φ s := fun hφ h => hφ.continuousAt.eventually (lt_mem_nhds h)
  have E : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s ∧ 0 < a + s * b ∧ 0 < h * (a + s * b) + d * (s - 1) ∧ 0 < a + d + s * (b - d) ∧
      0 < c + f * a + s * (f * b - e) := by
    refine (ev (φ := fun s => s) (by fun_prop) one_pos).and ((ev (φ := fun s => a + s * b) (by fun_prop) (by linarith)).and
      ((ev (φ := fun s => h * (a + s * b) + d * (s - 1)) (by fun_prop) ?_).and ((ev (φ := fun s => a + d + s * (b - d)) (by fun_prop) (by linarith)).and
      (ev (φ := fun s => c + f * a + s * (f * b - e)) (by fun_prop) ?_))))
    · have := mul_pos h0 ab; simpa using this
    · have := mul_nonneg f0 ab.le; nlinarith
  have Dval : ∀ s : ℝ, ⟪v - s • u, u⟫ = ⟪u, v⟫ - s * ⟪u, u⟫ ∧ ⟪v - s • u, v⟫ = ⟪v, v⟫ - s * ⟪u, v⟫ := fun s => by
    exact ⟨by rw [inner_sub_left, real_inner_smul_left, real_inner_comm u v], by rw [inner_sub_left, real_inner_smul_left]⟩
  have D3val : ∀ s : ℝ, ⟪v - s • u, a • u + b • v⟫ = a * (⟪u, v⟫ - s * ⟪u, u⟫) + b * (⟪v, v⟫ - s * ⟪u, v⟫) := fun s => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (Dval s).1, (Dval s).2]
  have low1 : ⟪v - (1 : ℝ) • u, a • u + b • v⟫ ≠ 0 := by rwa [one_smul, real_inner_comm]
  rw [D3val] at low1
  -- what remains after the choice of the view
  have fin : ∀ (s ρ δ : ℝ) (z : ℝ³), 0 < s → 0 < a + s * b → 0 < h * (a + s * b) + d * (s - 1) → 0 < a + d + s * (b - d) →
      0 < c + f * a + s * (f * b - e) → (z = u ∧ ρ = 1 ∨ z = v ∧ ρ = s) → 1 ≤ ρ → s ≤ ρ → 0 < δ * ⟪v - s • u, z⟫ →
      0 < δ * ⟪v - s • u, a • u + b • v⟫ → 0 < (1 + f) * (a + s * b) + (c - e) * ρ - (c + f * a + s * (f * b - e)) →
      IsLocallyRupert ({o, o + (a • u + b • v), o + ((h * a - d) / (1 + h)) • u + ((h * b + d) / (1 + h)) • v} ∪ {o + w + u, o + w + v, o + w} ∪
        {o + ((c + f * a) / (1 + (c - e) + f)) • u + ((f * b - e) / (1 + (c - e) + f)) • v + ((c - e) / (1 + (c - e) + f)) • w}) := by
    intro s ρ δ z s0 sab s5 s53 s6 hz ρ1 ρs Dz D3 gap
    refine of_view (x₅ := o + ((h * a - d) / (1 + h)) • u + ((h * b + d) / (1 + h)) • v)
      (x₆ := o + ((c + f * a) / (1 + (c - e) + f)) • u + ((f * b - e) / (1 + (c - e) + f)) • v + ((c - e) / (1 + (c - e) + f)) • w)
      (o := o) (w := w) (p₅ := (h * a - d) / (1 + h)) (q₅ := (h * b + d) / (1 + h)) (p₆ := (c + f * a) / (1 + (c - e) + f))
      (q₆ := (f * b - e) / (1 + (c - e) + f)) (k := (c - e) / (1 + (c - e) + f)) hκ wu wv s0 sab hz ρ1 ρs Dz D3 rfl ?_ ?_ rfl
      (div_pos (by linarith) N0) ((div_lt_one N0).2 (by linarith)) ?_ ?_
    · have e : (h * a - d) / (1 + h) + s * ((h * b + d) / (1 + h)) = (h * (a + s * b) + d * (s - 1)) / (1 + h) := by ring
      rw [e]; exact (div_pos s5 H0).le
    · have e : a + s * b - ((h * a - d) / (1 + h) + s * ((h * b + d) / (1 + h))) = (a + d + s * (b - d)) / (1 + h) := by
        field_simp; ring
      have := div_pos s53 H0; linarith
    · have e : (c + f * a) / (1 + (c - e) + f) + s * ((f * b - e) / (1 + (c - e) + f)) = (c + f * a + s * (f * b - e)) / (1 + (c - e) + f) := by ring
      rw [e]; exact div_pos s6 N0
    · have e : (1 - (c - e) / (1 + (c - e) + f)) * (a + s * b) + (c - e) / (1 + (c - e) + f) * ρ -
          ((c + f * a) / (1 + (c - e) + f) + s * ((f * b - e) / (1 + (c - e) + f))) =
          ((1 + f) * (a + s * b) + (c - e) * ρ - (c + f * a + s * (f * b - e))) / (1 + (c - e) + f) := by
        have := N0.ne'
        field_simp
        ring
      have := div_pos gap N0; linarith
  rcases lt_or_gt_of_ne low1 with neg | pos
  · -- the view is a little on the side `s < 1`, the right ends are `3` and `1`
    have E1 : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s * ⟪u, u⟫ - ⟪u, v⟫ ∧ 0 < -(a * (⟪u, v⟫ - s * ⟪u, u⟫) + b * (⟪v, v⟫ - s * ⟪u, v⟫)) ∧ 0 < a + s * b - e * (1 - s) := by
      refine (ev (φ := fun s => s * ⟪u, u⟫ - ⟪u, v⟫) (by fun_prop) (by linarith)).and
        ((ev (φ := fun s => -(a * (⟪u, v⟫ - s * ⟪u, u⟫) + b * (⟪v, v⟫ - s * ⟪u, v⟫))) (by fun_prop) (by linarith)).and
        (ev (φ := fun s => a + s * b - e * (1 - s)) (by fun_prop) (by linarith)))
    obtain ⟨s, ⟨⟨s0, sab, s5, s53, s6⟩, g1, g3, g4⟩, s1 : s < 1⟩ :=
      (((E.and E1).filter_mono (nhdsWithin_le_nhds (s := Set.Iio 1))).and self_mem_nhdsWithin).exists
    refine fin s 1 (-1) u s0 sab s5 s53 s6 (Or.inl ⟨rfl, rfl⟩) le_rfl s1.le (by rw [(Dval s).1]; linarith) (by rw [D3val]; linarith) ?_
    linear_combination g4
  · have E1 : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < ⟪v, v⟫ - s * ⟪u, v⟫ ∧ 0 < a * (⟪u, v⟫ - s * ⟪u, u⟫) + b * (⟪v, v⟫ - s * ⟪u, v⟫) ∧ 0 < a + s * b + c * (s - 1) := by
      refine (ev (φ := fun s => ⟪v, v⟫ - s * ⟪u, v⟫) (by fun_prop) (by linarith)).and
        ((ev (φ := fun s => a * (⟪u, v⟫ - s * ⟪u, u⟫) + b * (⟪v, v⟫ - s * ⟪u, v⟫)) (by fun_prop) (by linarith)).and
        (ev (φ := fun s => a + s * b + c * (s - 1)) (by fun_prop) (by linarith)))
    obtain ⟨s, ⟨⟨s0, sab, s5, s53, s6⟩, g1, g3, g4⟩, s1 : 1 < s⟩ :=
      (((E.and E1).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 1))).and self_mem_nhdsWithin).exists
    refine fin s s 1 v s0 sab s5 s53 s6 (Or.inr ⟨rfl, rfl⟩) s1.le le_rfl (by rw [(Dval s).2]; linarith) (by rw [D3val]; linarith) ?_
    linear_combination g4

/-- The hypotheses of `of_coords` can be satisfied: the unit basis, `a = 2`, `b = 1`, `d = h = f = e = 1`, `c = 2`. -/
example : ∃ u v w : ℝ³, ⟪cross u v, w⟫ ≠ 0 ∧ ⟪w, u⟫ = 0 ∧ ⟪w, v⟫ = 0 ∧ ⟪u, v⟫ < ⟪u, u⟫ ∧ ⟪u, v⟫ < ⟪v, v⟫ ∧
    ⟪(2 : ℝ) • u + (1 : ℝ) • v, v - u⟫ ≠ 0 := by
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], ?_⟩
  norm_num [cross, PiLp.inner_apply, Fin.sum_univ_three]

/-- The corners `1`, `2` and the edge `04` as in `of_coords`, for a solid with three caps with `b₁₂ = d₁` and `d₃ = 1`. -/
private theorem isLocallyRupert_of_right_angle {x : Fin 7 → ℝ³} {d₁ b₁₃ d₂ b₂₁ b₂₃ b₃₁ b₃₂ : ℝ} (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ d₁ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (n3 : IsCapWithNumbers x 3 1 2 4 1 b₃₁ b₃₂)
    (wu : ⟪x 4 - x 0, x 1 - x 4⟫ = 0) (wv : ⟪x 4 - x 0, x 2 - x 4⟫ = 0)
    (acute1 : ⟪x 1 - x 4, x 2 - x 4⟫ < ⟪x 1 - x 4, x 1 - x 4⟫) (acute2 : ⟪x 1 - x 4, x 2 - x 4⟫ < ⟪x 2 - x 4, x 2 - x 4⟫)
    (low : ⟪x 3 - x 0, x 2 - x 1⟫ ≠ 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨dd, bb, T, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := PathInTheBasePlane.tent_of_numbers hS n1 n2 n3
  have D1 : D dd bb 1 2 3 = 1 + b₁₃ := by simp only [D, e1, e2, e3]; ring
  have D2 : D dd bb 2 1 3 = 1 + (b₂₁ - d₂) + b₂₃ := by simp only [D, f1, f2, f3]; ring
  have D3 : D dd bb 3 1 2 = b₃₁ + b₃₂ := by simp only [D, g1, g2, g3]; ring
  have h13 : 0 < b₁₃ := e3 ▸ T.ci.b1
  have h23 : 0 < b₂₃ := f3 ▸ T.cj.b1
  have ab : 0 < b₃₁ + b₃₂ := D3 ▸ T.ck.D0
  have E5 := T.ci.eq
  have E6 := T.cj.eq
  have E4 := T.ck.eq
  rw [D1, e1, e2, e3] at E5
  rw [D2, f1, f2, f3] at E6
  rw [D3, g1, g2, g3] at E4
  have h : d₂ < b₂₁ := by
    have ij := T.ij
    have d0 := T.ci.d0
    rw [e1] at d0
    rw [e1, f1, e2, f2] at ij
    exact lt_of_mul_lt_mul_left ij d0.le
  set o := x 0 with ho
  set w := x 4 - x 0 with hw
  set u := x 1 - x 4 with hu
  set v := x 2 - x 4 with hv
  have x1 : x 1 = o + w + u := by rw [hw, hu]; abel
  have x2 : x 2 = o + w + v := by rw [hw, hv]; abel
  have x4 : x 4 = o + w := by rw [hw]; abel
  have y1 : x 1 - o = w + u := by rw [x1]; abel
  have y2 : x 2 - o = w + v := by rw [x2]; abel
  have y3 : x 3 - o = b₃₁ • u + b₃₂ • v := by
    rw [y1, y2] at E4
    linear_combination (norm := module) E4
  have x3 : x 3 = o + (b₃₁ • u + b₃₂ • v) := by rw [← y3]; abel
  have x5 : x 5 = o + ((b₁₃ * b₃₁ - d₁) / (1 + b₁₃)) • u + ((b₁₃ * b₃₂ + d₁) / (1 + b₁₃)) • v := by
    have H0 : (1 + b₁₃) ≠ 0 := by positivity
    have : x 5 - o = ((b₁₃ * b₃₁ - d₁) / (1 + b₁₃)) • u + ((b₁₃ * b₃₂ + d₁) / (1 + b₁₃)) • v := by
      rw [y1, y2, y3] at E5
      apply smul_right_injective ℝ³ H0
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ H0]
      rw [E5]; module
    rw [add_assoc, ← this]; abel
  have x6 : x 6 = o + ((b₂₁ + b₂₃ * b₃₁) / (1 + (b₂₁ - d₂) + b₂₃)) • u + ((b₂₃ * b₃₂ - d₂) / (1 + (b₂₁ - d₂) + b₂₃)) • v +
      ((b₂₁ - d₂) / (1 + (b₂₁ - d₂) + b₂₃)) • w := by
    have H0 : (1 + (b₂₁ - d₂) + b₂₃) ≠ 0 := by
      have : 0 < 1 + (b₂₁ - d₂) + b₂₃ := by linarith
      exact this.ne'
    have : x 6 - o = ((b₂₁ + b₂₃ * b₃₁) / (1 + (b₂₁ - d₂) + b₂₃)) • u + ((b₂₃ * b₃₂ - d₂) / (1 + (b₂₁ - d₂) + b₂₃)) • v +
        ((b₂₁ - d₂) / (1 + (b₂₁ - d₂) + b₂₃)) • w := by
      rw [y1, y2, y3] at E6
      apply smul_right_injective ℝ³ H0
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ H0]
      rw [E6]; module
    rw [add_assoc, add_assoc, ← add_assoc (_ • u), ← this]; abel
  have hκ : ⟪cross u v, w⟫ ≠ 0 := by
    intro h0
    obtain ⟨e, f, g, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := T.dual
    have prod : ∀ e f g p q r : ℝ³, ⟪cross e f, g⟫ * ⟪cross p q, r⟫ =
        ⟪e, p⟫ * (⟪f, q⟫ * ⟪g, r⟫ - ⟪f, r⟫ * ⟪g, q⟫) - ⟪e, q⟫ * (⟪f, p⟫ * ⟪g, r⟫ - ⟪f, r⟫ * ⟪g, p⟫) +
          ⟪e, r⟫ * (⟪f, p⟫ * ⟪g, q⟫ - ⟪f, q⟫ * ⟪g, p⟫) := fun e f g p q r => by
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have P := prod e f g (x 1 - o) (x 2 - o) (x 3 - o)
    have Q : ⟪cross (x 1 - o) (x 2 - o), x 3 - o⟫ = -(b₃₁ + b₃₂) * ⟪cross u v, w⟫ := by
      rw [y1, y2, y3]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [Q, h0, a1, a2, a3, a4, a5, a6, a7, a8, a9] at P
    norm_num at P
  have low' : ⟪b₃₁ • u + b₃₂ • v, v - u⟫ ≠ 0 := by
    have : v - u = x 2 - x 1 := by rw [hu, hv]; abel
    rwa [this, ← y3]
  have key := of_coords (o := o) (u := u) (v := v) (w := w) (d := d₁) (h := b₁₃) (e := d₂) (c := b₂₁) (f := b₂₃) (a := b₃₁) (b := b₃₂)
    hκ wu wv acute1 acute2 low' ab h13 h23.le h
  have img : univ.image x = ({x 0, x 3, x 5} ∪ {x 1, x 2, x 4} ∪ {x 6} : Finset ℝ³) := by
    have : (univ : Finset (Fin 7)) = {0, 3, 5} ∪ {1, 2, 4} ∪ {6} := by decide
    rw [this]; simp only [image_union, image_insert, image_singleton]
  rw [img, ← ho, x1, x2, x3, x4, x5, x6]
  exact key

/-- **A ratio of at most one**: the solid that `remains` leaves has three right angles. -/
private theorem isLocallyRupert_of_ratio_le_one {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} (T : Tent x d b 1 2 3 5 6 4) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 (d 1) (d 1) (b 1 3)) (n2 : IsCapWithNumbers x 2 1 3 6 (d 2) (b 2 1) (b 2 3)) (n3 : IsCapWithNumbers x 3 1 2 4 1 (b 3 1) (b 3 2))
    (e : b 1 2 = d 1) (e' : d 3 = 1) (h : b 3 2 < d 1) (h1 : b 3 2 ≤ 1) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have h2 : d 2 ≤ b 2 3 := by
    have jk := T.jk
    rw [e', mul_one] at jk
    have := mul_le_mul_of_nonneg_left h1 T.cj.b1.le
    linarith
  obtain ⟨A, B, Z, M, -, -⟩ := remains T hS.injective hN e e' h h1 h2
  refine hN ?_
  have ab : 0 < b 3 1 + b 3 2 := add_pos T.ck.b0 T.ck.b1
  have E4 := T.ck.eq
  have D3 : D d b 3 1 2 = b 3 1 + b 3 2 := by simp only [D, e']; ring
  rw [D3, e'] at E4
  have g11 : ⟪x 1 - x 0, x 1 - x 0⟫ = A + Z := M.ii
  have g22 : ⟪x 2 - x 0, x 2 - x 0⟫ = B + Z := M.jj
  have g12 : ⟪x 1 - x 0, x 2 - x 0⟫ = Z := by rw [M.ij]; ring
  have g13 : ⟪x 1 - x 0, x 3 - x 0⟫ = b 3 1 * A := by rw [M.ik]; ring
  have g23 : ⟪x 2 - x 0, x 3 - x 0⟫ = b 3 2 * B := by rw [M.jk]; ring
  have g33 : ⟪x 3 - x 0, x 3 - x 0⟫ = b 3 1 ^ 2 * A + b 3 2 ^ 2 * B := by rw [M.kk]; ring
  have low : b 3 2 * B < b 3 1 * A := by have := M.low; linarith
  -- the products with the edge to the cap `4`
  have h4 : ∀ y : ℝ³, (b 3 1 + b 3 2) * ⟪x 4 - x 0, y⟫ = -⟪x 3 - x 0, y⟫ + b 3 1 * ⟪x 1 - x 0, y⟫ + b 3 2 * ⟪x 2 - x 0, y⟫ := fun y => by
    have := congrArg (fun z => ⟪z, y⟫) E4
    simpa only [inner_add_left, real_inner_smul_left, neg_smul, inner_neg_left, one_mul] using this
  have g21 : ⟪x 2 - x 0, x 1 - x 0⟫ = Z := by rw [real_inner_comm, g12]
  have g31 : ⟪x 3 - x 0, x 1 - x 0⟫ = b 3 1 * A := by rw [real_inner_comm, g13]
  have g32 : ⟪x 3 - x 0, x 2 - x 0⟫ = b 3 2 * B := by rw [real_inner_comm, g23]
  have w1 : ⟪x 4 - x 0, x 1 - x 0⟫ = Z := by
    refine mul_left_cancel₀ ab.ne' ?_
    rw [h4, g31, g11, g21]; ring
  have w2 : ⟪x 4 - x 0, x 2 - x 0⟫ = Z := by
    refine mul_left_cancel₀ ab.ne' ?_
    rw [h4, g32, g12, g22]; ring
  have w3 : ⟪x 4 - x 0, x 3 - x 0⟫ = 0 := by
    refine mul_left_cancel₀ ab.ne' ?_
    rw [h4, g33, g13, g23]; ring
  have ww : ⟪x 4 - x 0, x 4 - x 0⟫ = Z := by
    refine mul_left_cancel₀ ab.ne' ?_
    rw [h4, real_inner_comm (x 4 - x 0) (x 3 - x 0), w3, real_inner_comm (x 4 - x 0) (x 1 - x 0), w1,
      real_inner_comm (x 4 - x 0) (x 2 - x 0), w2]; ring
  have eu : x 1 - x 4 = (x 1 - x 0) - (x 4 - x 0) := by abel
  have ev : x 2 - x 4 = (x 2 - x 0) - (x 4 - x 0) := by abel
  have sub2 : ∀ p q r : ℝ³, ⟪p - r, q - r⟫ = ⟪p, q⟫ - ⟪r, p⟫ - ⟪r, q⟫ + ⟪r, r⟫ := fun p q r => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm p r]; ring
  have uu : ⟪x 1 - x 4, x 1 - x 4⟫ = A := by rw [eu, sub2, g11, w1, ww]; ring
  have vv : ⟪x 2 - x 4, x 2 - x 4⟫ = B := by rw [ev, sub2, g22, w2, ww]; ring
  have uv : ⟪x 1 - x 4, x 2 - x 4⟫ = 0 := by rw [eu, ev, sub2, g12, w1, w2, ww]; ring
  refine isLocallyRupert_of_right_angle hS n1 n2 n3 ?_ ?_ (by rw [uv, uu]; exact M.A0) (by rw [uv, vv]; exact M.B0) ?_
  · rw [eu, inner_sub_right, w1, ww, sub_self]
  · rw [ev, inner_sub_right, w2, ww, sub_self]
  · have e21 : x 2 - x 1 = (x 2 - x 0) - (x 1 - x 0) := by abel
    rw [e21, inner_sub_right, g32, g31]
    exact (sub_neg.2 low).ne

end Minimality.TieOfTwoFaces

namespace MinimalityExtra

open Minimality.TieOfTwoFaces in
theorem tricappedWithTwoParallelFacesLocally : TricappedWithTwoParallelFacesLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 e e' cases
  rcases le_or_gt d₁ b₃₂ with h | h
  · exact tricappedFaceParallelToBaseEdgeLocally x d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ hS n1 n3 e (.inr h)
  replace hS : Minimality.TricappedViews.Solid x := hS
  obtain ⟨d, b, T, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := Minimality.PathInTheBasePlane.tent_of_numbers hS n1 n2 n3
  rcases le_or_gt (b 3 2) 1 with h1 | h1
  · rw [e] at n1
    rw [e'] at n3
    exact isLocallyRupert_of_ratio_le_one T hS n1 n2 n3 e e' h h1
  · obtain ⟨c2, c3⟩ := (cases.resolve_left h1.not_ge).resolve_left h.not_ge
    exact isLocallyRupert_of_one_lt_ratio T hS.injective e e' h h1 c2 c3

end MinimalityExtra
