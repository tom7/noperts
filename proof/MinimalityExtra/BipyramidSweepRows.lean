module

public import MinimalityExtra.BipyramidSweepFaces

/-!
# A bipyramid over a pentagon with a sweep through a face: the rows

Four outlines of a solid that is not locally Rupert, and what they say about heights. The views are given by their coefficients at `p`, `e`, `g`.

- `rows_d2`: the outline `1 5 3 6`, on the views `b (e - s1 g) + ε (R g - p)` for small `ε ≥ 0`.
- `row_wall`: the outline `0 5 2 6`, at the view `p - b e + (b - I) g`.
- `row_sweep`: the outline `0 5 3 4` or `5 0 4 3 2`, at the view `α p + b e - (b s1 + α R) g`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SweepThroughAFace

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring ringFaces outline_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N : ℝ}

theorem view_pos {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ} (h : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) {vp ve vg : ℝ} (hq : 0 < q vp ve vg) :
    0 < ⟪n, view x vp ve vg⟫ := by
  obtain ⟨t, t0, h⟩ := h
  rw [h]; exact mul_pos t0 hq

theorem view_neg {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ} (h : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) {vp ve vg : ℝ} (hq : q vp ve vg < 0) :
    ⟪n, view x vp ve vg⟫ < 0 := by
  obtain ⟨t, t0, h⟩ := h
  rw [h]; exact mul_neg_of_pos_of_neg t0 hq

theorem ne_zero_of_pos {n w : ℝ³} (h : 0 < ⟪n, w⟫) : w ≠ 0 := by
  rintro rfl
  rw [inner_zero_right] at h
  exact lt_irrefl _ h

theorem injective (W : Ring x U V a b m i d f J c k) : Function.Injective x := by
  intro p q e
  by_contra hpq
  have hn : ∀ t, IsOuterNormal x (ringFaces t) (![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] t) := by
    intro t
    fin_cases t
    exacts [W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4]
  have sep : ∀ p q : Fin 7, p ≠ q → ∃ t, p ∈ ringFaces t ∧ q ∉ ringFaces t := by
    unfold ringFaces; decide
  obtain ⟨t, tp, tq⟩ := sep p q hpq
  have h := off (hn t) q p tq tp
  rw [e, sub_self, inner_zero_right] at h
  exact lt_irrefl _ h

/-- Values that are positive at `0` stay positive for small `ε > 0`. -/
theorem small {q : ℝ → ℝ} (c : Continuous q) (h : 0 < q 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < q ε :=
  nhdsWithin_le_nhds (c.continuousAt.eventually (eventually_gt_nhds h))

/-- A weak row in the views near a view holds at this view. -/
theorem limit {w : ℝ → ℝ³} {z : ℝ³} (c : Continuous w) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪w ε, z⟫) : 0 ≤ ⟪w 0, z⟫ := by
  have c' : Continuous fun ε => ⟪w ε, z⟫ := c.inner continuous_const
  exact ge_of_tendsto ((c'.tendsto 0).mono_left nhdsWithin_le_nhds) h

theorem rise {p q w : ℝ³} (h : ⟪p, w⟫ ≤ ⟪q, w⟫) : 0 ≤ ⟪w, q - p⟫ := by
  rw [real_inner_comm, inner_sub_left]; exact sub_nonneg.2 h

/-- A quadrilateral outline in which the diagonal `r 1 r 3` crosses the diagonal `r 0 r 2` in front: the ends of the first one are higher. -/
theorem quad_front {w : ℝ³} {r : Fin 4 → Fin 7} (hx : Function.Injective x) (hr : Function.Injective r) (ho : HasOutline x w r) (hL : ¬ IsLocallyRupert
    (univ.image x))
    {l u t : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (t0 : 0 < t) (cross : l • x (r 1) + (1 - l) • x (r 3) - (u • x (r 0) + (1 - u) • x (r
        2)) = t • w) :
    max ⟪x (r 0), w⟫ ⟪x (r 2), w⟫ ≤ min ⟪x (r 1), w⟫ ⟪x (r 3), w⟫ := by
  refine (quadrilateralOutlineAlternates x w r hx hr ho hL).resolve_left fun h => ?_
  have h' := congrArg (fun z => ⟪z, w⟫) cross
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h'
  have pos : 0 < t * ⟪w, w⟫ := mul_pos t0 (real_inner_self_pos.2 ho.1)
  obtain ⟨h1, h3⟩ := max_le_iff.1 h
  obtain ⟨h10, h12⟩ := le_min_iff.1 h1
  obtain ⟨h30, h32⟩ := le_min_iff.1 h3
  have l2 := sub_nonneg.2 l1
  have u2 := sub_nonneg.2 u1
  have A : l * ⟪x (r 1), w⟫ + (1 - l) * ⟪x (r 3), w⟫ ≤ max ⟪x (r 1), w⟫ ⟪x (r 3), w⟫ := by
    have := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ⟪x (r 1), w⟫ ⟪x (r 3), w⟫) l0) (mul_le_mul_of_nonneg_left (le_max_right ⟪x (r 1), w⟫ ⟪x (r
        3), w⟫) l2)
    linarith
  have B : min ⟪x (r 0), w⟫ ⟪x (r 2), w⟫ ≤ u * ⟪x (r 0), w⟫ + (1 - u) * ⟪x (r 2), w⟫ := by
    have := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ⟪x (r 0), w⟫ ⟪x (r 2), w⟫) u0) (mul_le_mul_of_nonneg_left (min_le_right ⟪x (r 0), w⟫ ⟪x (r
        2), w⟫) u2)
    linarith
  linarith

/-- The outline `1 5 3 6`. -/
theorem outline_d2 (W : Shape x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (hL : ¬ IsLocallyRupert
    (univ.image x))
    {ε δ : ℝ} (ε0 : 0 < ε) (δ0 : 0 < δ) (h1 : -ε + (m * G + 1 - a) / b * b + G * (ε * R + δ - b * s1) < 0) (h3 : ε * R + δ < b * s1)
    (h6 : N * (-ε) + (N + m - a) / b * b + (ε * R + δ - b * s1) < 0) (h7 : ε < 1)
    (hi : d / b * ε < i) :
    0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 6 - x 1⟫ ∧ 0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x
        6 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have i1 : i < 1 := W.iJ.trans W.J1
  have d0 := W.d0
  have s10 := W.s10
  have n0 := W.n0
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨w, hw⟩ : ∃ w, w = view x (-ε) b (ε * R + δ - b * s1) := ⟨_, rfl⟩
  have p0 : 0 < ⟪U 0, w⟫ := hw ▸ view_pos Vl.u0 (by linarith)
  have p1 : ⟪U 1, w⟫ < 0 := hw ▸ view_neg Vl.u1 h1
  have p2 : ⟪U 2, w⟫ < 0 := by
    rw [hw]; refine view_neg Vl.u2 ?_
    rw [neg_mul, div_mul_cancel₀ _ bb]
    have := add_pos (mul_pos ε0 (one_pos.trans R1)) δ0
    linarith
  have p3 : 0 < ⟪U 3, w⟫ := hw ▸ view_pos Vl.u3 (by linarith)
  have p5 : 0 < ⟪V 0, w⟫ := by
    rw [hw]; refine view_pos Vl.v0 ?_
    have HR : H < R := by
      have h : 0 < J * (R - H) := by
        rw [Vl.HR]
        have := mul_pos W.c0 (sub_pos.2 Vl.ss)
        linarith
      exact sub_pos.1 (pos_of_mul_pos_right h (i0.trans W.iJ).le)
    have h1 := mul_pos b0 (sub_pos.2 Vl.ss)
    have h2 := mul_pos ε0 (sub_pos.2 HR)
    linarith
  have p6 : ⟪V 1, w⟫ < 0 := hw ▸ view_neg Vl.v1 h6
  have p7 : ⟪V 2, w⟫ < 0 := by
    rw [hw]; refine view_neg Vl.v2 ?_
    rw [div_self bb]; linarith
  have p8 : 0 < ⟪V 3, w⟫ := hw ▸ view_pos Vl.v3 (by linarith)
  have ho : HasOutline x w ![1, 5, 3, 6] := by
    refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p0, p3, p8, p5]
    · fin_cases j
      exacts [p1, p2, p7, p6]
  -- the crossing of `56` over `13`
  obtain ⟨D, hD⟩ : ∃ D, D = i + (1 - i) * R + d / b * (ε * (R - 1) + δ) := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by
    have h1 := mul_le_mul_of_nonneg_left R1.le (sub_nonneg.2 i1.le)
    have h2 := mul_nonneg (div_pos d0 b0).le (add_pos (mul_pos ε0 (sub_pos.2 R1)) δ0).le
    linarith
  have D0 : 0 < D := one_pos.trans_le D1
  obtain ⟨u, hu⟩ : ∃ u, u = D⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ inv_pos.2 D0
  have u1 : u ≤ 1 := hu ▸ inv_le_one_of_one_le₀ D1
  have uD : u * D = 1 := by rw [hu, inv_mul_cancel₀ D0.ne']
  have l0 : 0 ≤ u * (i - d / b * ε) := mul_nonneg u0.le (sub_pos.2 hi).le
  have l1 : u * (i - d / b * ε) ≤ 1 := by
    have h1 : i - d / b * ε ≤ 1 := by linarith [mul_pos (div_pos d0 b0) ε0]
    exact (mul_le_mul_of_nonneg_left h1 u0.le).trans (by rwa [mul_one])
  have cross : (u * (i - d / b * ε)) • x (![1, 5, 3, 6] 1) + (1 - u * (i - d / b * ε)) • x (![1, 5, 3, 6] 3) - (u • x (![1, 5, 3, 6] 0) + (1 - u) • x (![1,
      5, 3, 6] 2)) =
      (u * (d / b)) • w := by
    change (u * (i - d / b * ε)) • x 5 + (1 - u * (i - d / b * ε)) • x 6 - (u • x 1 + (1 - u) • x 3) = (u * (d / b)) • w
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    have key : u * (i + f - d * s1 + d / b * (ε * (R - 1) + δ)) = 1 := by
      have e : i + f - d * s1 = i + (1 - i) * R := by linear_combination -W.hR
      rw [e, ← hD, uD]
    rw [e1, e5, e6, W.hB, hw, view]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp at key ⊢; linear_combination -key)
  have h := quad_front (injective Wr) (by decide) ho hL l0 l1 u0.le u1 (mul_pos u0 (div_pos d0 b0)) cross
  change max ⟪x 1, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 6, w⟫ at h
  obtain ⟨h1, h3⟩ := max_le_iff.1 h
  obtain ⟨h15, h16⟩ := le_min_iff.1 h1
  obtain ⟨-, h36⟩ := le_min_iff.1 h3
  rw [← hw]
  exact ⟨rise h15, rise h16, rise h36⟩

theorem continuous_view {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) : Continuous fun ε => view x (p ε) (q ε) (r ε) := by
  unfold view; fun_prop

/-- The rows of the outline `1 5 3 6` at `b (e - s1 g)` and next to it. -/
theorem rows_d2 (W : Shape x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (an : m - b * s1 < a - 1)
    (hL : ¬ IsLocallyRupert (univ.image x)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-ε) b (ε * R - b * s1), x 5 - x 1⟫) ∧
      0 ≤ ⟪view x 0 b (-(b * s1)), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x 0 b (-(b * s1)), x 6 - x 1⟫ ∧ 0 ≤ ⟪view x 0 b (-(b * s1)), x 6 - x 3⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.toRing.pos
  have bb : b ≠ 0 := b0.ne'
  have s10 := W.s10
  have n0 := W.n0
  have E1 : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
  have E6 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ bb
  have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-ε + (m * G + 1 - a) / b * b + G * (ε * R - b * s1)) := by
    refine small (by fun_prop) ?_
    have h1 := mul_le_mul_of_nonneg_left Vl.G1.le (sub_pos.2 n0).le
    rw [E1]; linarith
  have A3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b * s1 - ε * R := small (by fun_prop) (by simpa using mul_pos b0 s10)
  have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * (-ε) + (N + m - a) / b * b + (ε * R - b * s1)) := by
    refine small (by fun_prop) ?_
    rw [E6]; have := Vl.N1; norm_num; linarith
  have A7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε := small (by fun_prop) (by norm_num)
  have Ai : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < i - d / b * ε := small (by fun_prop) (by simpa using i0)
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-ε) b (ε * R - b * s1), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-ε) b (ε * R - b * s1), x 6 - x 1⟫ ∧
      0 ≤ ⟪view x (-ε) b (ε * R - b * s1), x 6 - x 3⟫ := by
    filter_upwards [A1, A3, A6, A7, Ai, self_mem_nhdsWithin] with ε h1 h3 h6 h7 hi (ε0 : 0 < ε)
    have B1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < -(-ε + (m * G + 1 - a) / b * b + G * (ε * R + δ - b * s1)) := small (by fun_prop) (by simpa using h1)
    have B3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < b * s1 - (ε * R + δ) := small (by fun_prop) (by simpa using h3)
    have B6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < -(N * (-ε) + (N + m - a) / b * b + (ε * R + δ - b * s1)) := small (by fun_prop) (by simpa using h6)
    have two : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 6 - x 1⟫ ∧
        0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 6 - x 3⟫ := by
      filter_upwards [B1, B3, B6, self_mem_nhdsWithin] with δ k1 k3 k6 (δ0 : 0 < δ)
      exact outline_d2 W Vl R1 hL ε0 δ0 (neg_pos.1 k1) (sub_pos.1 k3) (neg_pos.1 k6) (sub_pos.1 h7) (sub_pos.1 hi)
    have c : Continuous fun δ => view x (-ε) b (ε * R + δ - b * s1) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
    refine ⟨?_, ?_, ?_⟩
    · simpa using limit c (two.mono fun _ h => h.1)
    · simpa using limit c (two.mono fun _ h => h.2.1)
    · simpa using limit c (two.mono fun _ h => h.2.2)
  have c : Continuous fun ε => view x (-ε) b (ε * R - b * s1) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  refine ⟨all.mono fun _ h => h.1, ?_, ?_, ?_⟩
  · simpa using limit c (all.mono fun _ h => h.1)
  · simpa using limit c (all.mono fun _ h => h.2.1)
  · simpa using limit c (all.mono fun _ h => h.2.2)

/-- **The row of the outline `0 5 2 6`.** -/
theorem row_wall (W : Shape x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (c1 : 1 < c)
    (W0 : 0 < b - m - (1 - c - k) / J) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x 1 (-b) (b - (1 - c - k) / J), x 5 - x 0⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have J1 := W.J1
  have c0 := W.c0
  have bb : b ≠ 0 := b0.ne'
  have s10 := W.s10
  have s1l : s1 < 1 := Vl.ss.trans Vl.s01
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  have JI : J * I = 1 - c - k := by rw [hI, mul_div_cancel₀ _ J0.ne']
  have I0 : I < 0 := neg_of_mul_neg_right (a := J) (by linarith) J0.le
  have bI : 0 < b - I := by linarith
  have F0 : (1 - J - c) / k < 0 := div_neg_of_neg_of_pos (by linarith) k0
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 (W.iJ.trans J1)).ne')
  have HI : J * (H - I) = c * (1 - s0) := by
    have h1 : J * H + c * s0 + k = 1 := by
      have := Vl.HR
      linear_combination -this - eR
    linear_combination h1 - JI
  rw [← hI] at W0 ⊢
  -- the crossing of `56` over `02`
  obtain ⟨E, hE⟩ : ∃ E, E = a * b * (J + k) + c * a * (1 + b - I) + b * (b - m - I) := ⟨_, rfl⟩
  have E0 : 0 < E := by
    have h1 := mul_pos (mul_pos a0 b0) (add_pos J0 k0)
    have h2 := mul_pos (mul_pos c0 a0) (show 0 < 1 + b - I by linarith)
    have h3 := mul_pos b0 W0
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = b * (a + (b - m - I)) / E := ⟨_, rfl⟩
  have uE : u * E = b * (a + (b - m - I)) := by rw [hu, div_mul_cancel₀ _ E0.ne']
  have u0 : 0 < u := hu ▸ div_pos (mul_pos b0 (add_pos a0 W0)) E0
  have u1 : u ≤ 1 := by
    rw [hu, div_le_one E0]
    have key : E - b * (a + (b - m - I)) = a * (c * (1 - I) + b * (J + c + k - 1)) := by rw [hE]; ring
    have h1 := mul_nonneg c0.le (show 0 ≤ 1 - I by linarith)
    have h2 := mul_nonneg b0.le (show 0 ≤ J + c + k - 1 by linarith [W.Jc])
    have := mul_nonneg a0.le (add_nonneg h1 h2)
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = u * c / b - (1 - u) / a := ⟨_, rfl⟩
  have t0 : 0 < t := by
    have e1 : t * (a * b) = u * (a * c + b) - b := by rw [ht]; field_simp; ring
    have e2 : (u * (a * c + b) - b) * E = b * (a * (c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1))) := by
      linear_combination (a * c + b) * uE - b * hE + a * b * b * eR
    have h1 : 0 < (u * (a * c + b) - b) * E := e2 ▸ mul_pos b0 (mul_pos a0 (sub_pos.2 W.last))
    have h2 := pos_of_mul_pos_left h1 E0.le
    exact pos_of_mul_pos_left (e1 ▸ h2) (mul_pos a0 b0).le
  have u2 : 0 ≤ (1 - u) / a := div_nonneg (sub_nonneg.2 u1) a0.le
  have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (1 + ε) (-b) (b - I - ε), x 5 - x 0⟫ := by
    have A2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b - m - I - ε := small (by fun_prop) (by simpa using W0)
    have A3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b - I - ε := small (by fun_prop) (by simpa using bI)
    have A4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * (b - I - ε)) := by
      refine small (by fun_prop) ?_
      have := mul_neg_of_neg_of_pos F0 bI
      norm_num; linarith [W.bge]
    have A5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -b + (b - I - ε) := by
      refine small (by fun_prop) ?_
      have h1 : 0 < J * (H - I) := HI ▸ mul_pos c0 (sub_pos.2 Vl.s01)
      have h2 := pos_of_mul_pos_right h1 J0.le
      have h3 := mul_pos b0 (sub_pos.2 Vl.s01)
      norm_num; linarith
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -b + (b - I - ε) := by
      refine small (by fun_prop) ?_
      rw [mul_neg, div_mul_cancel₀ _ bb]; norm_num; linarith
    filter_upwards [A2, A3, A4, A5, A6, self_mem_nhdsWithin] with ε h2 h3 h4 h5 h6 (ε0 : 0 < ε)
    obtain ⟨w, hw⟩ : ∃ w, w = view x (1 + ε) (-b) (b - I - ε) := ⟨_, rfl⟩
    have p0 : 0 < ⟪U 0, w⟫ := by
      rw [hw]; refine view_pos Vl.u0 ?_
      have h1 := mul_pos ε0 (sub_pos.2 R1)
      have h7 := mul_pos b0 (sub_pos.2 s1l)
      linarith
    have p1 : 0 < ⟪U 1, w⟫ := by
      rw [hw]; refine view_pos Vl.u1 ?_
      have e : 1 + ε + (m * G + 1 - a) / b * -b + G * (b - I - ε) = a + G * (b - m - I) + ε * (1 - G) := by field_simp; ring
      rw [e]
      exact add_pos (add_pos a0 (mul_pos Vl.G0 W0)) (mul_pos ε0 (sub_pos.2 Vl.G1))
    have p2 : ⟪U 2, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.u2 ?_
      rw [neg_mul_neg, div_mul_cancel₀ _ bb]; linarith
    have p3 : ⟪U 3, w⟫ < 0 := hw ▸ view_neg Vl.u3 (by linarith)
    have p4 : ⟪U 4, w⟫ < 0 := hw ▸ view_neg Vl.u4 (neg_pos.1 h4)
    have p5 : 0 < ⟪V 0, w⟫ := hw ▸ view_pos Vl.v0 h5
    have p6 : 0 < ⟪V 1, w⟫ := hw ▸ view_pos Vl.v1 h6
    have p7 : ⟪V 2, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.v2 ?_
      rw [neg_div, div_self bb]; linarith
    have p9 : ⟪V 4, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.v4 ?_
      rw [← hI]
      have := mul_pos ε0 (show 0 < 1 - I by linarith)
      linarith
    have ho : HasOutline x w ![0, 5, 2, 6] := by
      refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
      · fin_cases j
        exacts [p0, p1, p6, p5]
      · fin_cases j
        exacts [p4, p2, p7, p9]
    obtain ⟨l, hl⟩ : ∃ l, l = u * J + (1 - u) / a + t * (1 + ε) := ⟨_, rfl⟩
    have l0 : 0 ≤ l := hl ▸ add_nonneg (add_nonneg (mul_pos u0 J0).le u2) (mul_pos t0 (by linarith)).le
    have l' : 1 - l = u * k + (1 - u) / a * m + t * (b - I - ε) := by
      have key : u * (J + k) + (1 - u) / a * (1 + m) + t * (1 + b - I) = 1 := by
        rw [ht]; field_simp
        linear_combination uE - u * hE
      rw [hl]; linear_combination -key
    have l1 : l ≤ 1 := by
      have := add_nonneg (add_nonneg (mul_pos u0 k0).le (mul_nonneg u2 m0.le)) (mul_pos t0 h3).le
      linarith
    have cross : l • x (![0, 5, 2, 6] 1) + (1 - l) • x (![0, 5, 2, 6] 3) - (u • x (![0, 5, 2, 6] 0) + (1 - u) • x (![0, 5, 2, 6] 2)) = t • w := by
      change l • x 5 + (1 - l) • x 6 - (u • x 0 + (1 - u) • x 2) = t • w
      have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
      have e2 : x 2 = x 3 + (x 2 - x 3) := by abel
      have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
      have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
      rw [e0, e2, e5, e6, eC, W.hA, hw, view, l', hl]
      generalize x 5 - x 3 = p
      generalize x 4 - x 3 = e
      generalize x 6 - x 3 = g
      have a1 := a0.ne'
      have key : u * (J + k) + (1 - u) / a * (1 + m) + t * (1 + b - I) = 1 := by
        rw [ht]; field_simp
        linear_combination uE - u * hE
      match_scalars
      all_goals first
        | ring1
        | linear_combination key
        | (rw [ht]; field_simp; done)
        | (rw [ht]; field_simp; ring1)
    have h := quad_front (injective Wr) (by decide) ho hL l0 l1 u0.le u1 t0 cross
    change max ⟪x 0, w⟫ ⟪x 2, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 6, w⟫ at h
    have h05 := (le_min_iff.1 (max_le_iff.1 h).1).1
    rw [← hw]
    exact rise h05
  have c : Continuous fun ε => view x (1 + ε) (-b) (b - I - ε) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  simpa using limit c all

/-- **The row at the exit of the sweep.** The outline is `0 5 3 4` or `5 0 4 3 2`, according to the side of the face `235`. -/
theorem row_sweep (W : Shape x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (an : m - b * s1 < a - 1) (c1 :
    1 < c)
    {al : ℝ} (al0 : 0 < al) (eal : al * (R - (1 - c - k) / J) = b * (1 - s1)) (ra : d / (b * (1 - i)) * al < 1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x al b (-(b * s1 + al * R)), x 4 - x 0⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have J1 := W.J1
  have c0 := W.c0
  have bb : b ≠ 0 := b0.ne'
  have s10 := W.s10
  have n0 := W.n0
  have s1l : s1 < 1 := Vl.ss.trans Vl.s01
  have R0 : 0 < R := one_pos.trans R1
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  have JI : J * I = 1 - c - k := by rw [hI, mul_div_cancel₀ _ J0.ne']
  have I0 : I < 0 := neg_of_mul_neg_right (a := J) (by linarith) J0.le
  have RI : 0 < R - I := by linarith
  rw [← hI] at eal
  have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 (W.iJ.trans J1)).ne')
  have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    conv_rhs => rw [W.hm]
    module
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (al + ε) b (-(b * s1 + (al + ε) * R + ε)), x 4 - x 0⟫ := by
    have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(al + ε + (m * G + 1 - a) / b * b + G * -(b * s1 + (al + ε) * R + ε)) := by
      refine small (by fun_prop) ?_
      -- `U 1` at the exit is `-(a - 1 - n G) (1 - ρ al)`
      have key : (1 - G * R) * (b * (1 - i)) = d * (a - 1 - (m - b * s1) * G) := by
        have e : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by
          obtain ⟨t, t0, h⟩ := Vl.u1
          -- the face `125` contains the vertex `1`
          have h1 : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := by
            have := on W.a1 1 5
            rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), inner_sub_right] at this
            exact sub_eq_zero.1 this
          have v : ∀ vp ve vg, vp * ⟪U 1, x 5 - x 3⟫ + ve * ⟪U 1, x 4 - x 3⟫ + vg * ⟪U 1, x 6 - x 3⟫ = t * (vp + (m * G + 1 - a) / b * ve + G * vg) :=
            fun vp ve vg => by rw [← inner_view]; exact h vp ve vg
          have vp := v 1 0 0
          have ve := v 0 1 0
          have vg := v 0 0 1
          norm_num at vp ve vg
          rw [(Wr.ev (U 1)).2.2, vp, ve, vg] at h1
          have h2 : t * (G * (b * f - d * m) - (b * (1 - i) - d * (a - 1))) = 0 := by
            field_simp at h1
            linear_combination t * h1
          exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left t0.ne')
        linear_combination -G * b * W.hR - e
      have h1 : 0 < a - 1 - (m - b * s1) * G := by
        have := mul_le_mul_of_nonneg_left Vl.G1.le (sub_pos.2 n0).le
        linarith
      have j0 : 0 < b * (1 - i) := mul_pos b0 (sub_pos.2 (W.iJ.trans J1))
      have h2 : d * al < b * (1 - i) := by
        rw [div_mul_eq_mul_div, div_lt_one j0] at ra; exact ra
      have e : (al + (m * G + 1 - a) / b * b + G * -(b * s1 + al * R)) * (b * (1 - i)) = -((a - 1 - (m - b * s1) * G) * (b * (1 - i) - d * al)) := by
        rw [div_mul_cancel₀ _ bb]; linear_combination al * key
      have h3 : (al + (m * G + 1 - a) / b * b + G * -(b * s1 + al * R)) * (b * (1 - i)) < 0 := e ▸ neg_neg_of_pos (mul_pos h1 (sub_pos.2 h2))
      have h4 := neg_of_mul_neg_left h3 j0.le
      simp only [add_zero]
      exact neg_pos.2 h4
    have A5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * (al + ε) + s0 * b + -(b * s1 + (al + ε) * R + ε)) := by
      refine small (by fun_prop) ?_
      have key : J * (b * (s0 - s1) - al * (R - H)) * (R - I) = -(b * (R - 1) * (1 - s0)) := by
        have e1 : J * (R - I) = R - 1 + c * (1 - s1) := by linear_combination -JI - eR
        linear_combination b * (s0 - s1) * e1 - al * (R - I) * Vl.HR - (R - 1 + c * (s0 - s1)) * eal
      have h1 : J * (b * (s0 - s1) - al * (R - H)) * (R - I) < 0 := key ▸ neg_neg_of_pos (mul_pos (mul_pos b0 (sub_pos.2 R1)) (sub_pos.2 Vl.s01))
      have h2 := neg_of_mul_neg_left h1 RI.le
      have h3 := neg_of_mul_neg_right h2 J0.le
      norm_num; linarith
    have A6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), al * R < m - b * s1 → 0 < m - b * s1 - ((al + ε) * R + ε) := by
      rcases lt_or_ge (al * R) (m - b * s1) with h | h
      · have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m - b * s1 - ((al + ε) * R + ε) := small (by fun_prop) (by simpa using h)
        exact this.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' (not_lt.2 h)
    filter_upwards [A1, A5, A6, self_mem_nhdsWithin] with ε h1 h5 h6 (ε0 : 0 < ε)
    obtain ⟨l, hl⟩ : ∃ l, l = al + ε := ⟨_, rfl⟩
    have l0 : 0 < l := hl ▸ add_pos al0 ε0
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = b * s1 + l * R + ε := ⟨_, rfl⟩
    have Q0 : 0 < Q := hQ ▸ add_pos (add_pos (mul_pos b0 s10) (mul_pos l0 R0)) ε0
    rw [← hl] at h1 h5 ⊢
    rw [← hQ] at h1 h5 ⊢
    obtain ⟨w, hw⟩ : ∃ w, w = view x l b (-Q) := ⟨_, rfl⟩
    have p0 : ⟪U 0, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.u0 ?_
      rw [hQ]; linarith
    have p1 : ⟪U 1, w⟫ < 0 := hw ▸ view_neg Vl.u1 (neg_pos.1 h1)
    have p3 : 0 < ⟪U 3, w⟫ := hw ▸ view_pos Vl.u3 (by linarith)
    have p4 : 0 < ⟪U 4, w⟫ := by
      rw [hw]; refine view_pos Vl.u4 ?_
      have := mul_nonneg_of_nonpos_of_nonpos F0 (neg_nonpos.2 Q0.le)
      linarith
    have p5 : ⟪V 0, w⟫ < 0 := hw ▸ view_neg Vl.v0 (neg_pos.1 h5)
    have p6 : ⟪V 1, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.v1 ?_
      rw [div_mul_cancel₀ _ bb, hQ]
      have := mul_pos l0 (show 0 < R - N by linarith [Vl.N1])
      linarith [Vl.N1]
    have p7 : ⟪V 2, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.v2 ?_
      rw [div_self bb]; linarith
    have p8 : ⟪V 3, w⟫ < 0 := hw ▸ view_neg Vl.v3 (by linarith)
    have p9 : ⟪V 4, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.v4 ?_
      rw [← hI, hQ, hl]
      have := mul_pos ε0 RI
      linarith
    have w0 : w ≠ 0 := ne_zero_of_pos p3
    have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
    have e2 : x 2 = x 3 + (x 2 - x 3) := by abel
    have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    rw [← hw]
    rcases lt_or_ge (al * R) (m - b * s1) with c2 | c2
    · -- the outline `0 5 3 4`
      have side : l * R + ε < m - b * s1 := by rw [hl]; exact sub_pos.1 (h6 c2)
      have p2 : ⟪U 2, w⟫ < 0 := by
        rw [hw]; refine view_neg Vl.u2 ?_
        rw [neg_mul, div_mul_cancel₀ _ bb, hQ]; linarith
      have ho : HasOutline x w ![0, 5, 3, 4] := by
        refine outline_of Wr w0 _ ![4, 3, 3, 4] ![0, 2, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [p4, p3, p3, p4]
        · fin_cases j
          exacts [p0, p2, p8, p9]
      obtain ⟨E, hE⟩ : ∃ E, E = k * (l + b) + (J + c) * Q := ⟨_, rfl⟩
      have E0 : 0 < E := hE ▸ add_pos (mul_pos k0 (add_pos l0 b0)) (mul_pos (add_pos J0 c0) Q0)
      obtain ⟨t, ht⟩ : ∃ t, t = k / E := ⟨_, rfl⟩
      have t0 : 0 < t := ht ▸ div_pos k0 E0
      obtain ⟨u, hu⟩ : ∃ u, u = Q / E := ⟨_, rfl⟩
      have u0 : 0 ≤ u := hu ▸ (div_pos Q0 E0).le
      have u1 : u ≤ 1 := by
        rw [hu, div_le_one E0, hE]
        have h1 := mul_pos k0 (add_pos l0 b0)
        have h2 := mul_le_mul_of_nonneg_right W.Jc Q0.le
        linarith
      obtain ⟨z, hz⟩ : ∃ z, z = u * J + t * l := ⟨_, rfl⟩
      have sum : u * (J + c) + t * (l + b) = 1 := by
        rw [hu, ht]; field_simp; linear_combination -hE
      have z0 : 0 ≤ z := hz ▸ add_nonneg (mul_nonneg u0 J0.le) (mul_pos t0 l0).le
      have z' : 1 - z = u * c + t * b := by rw [hz]; linear_combination -sum
      have z1 : z ≤ 1 := by
        have := add_nonneg (mul_nonneg u0 c0.le) (mul_pos t0 b0).le
        linarith
      have cross : z • x (![0, 5, 3, 4] 1) + (1 - z) • x (![0, 5, 3, 4] 3) - (u • x (![0, 5, 3, 4] 0) + (1 - u) • x (![0, 5, 3, 4] 2)) = t • w := by
        change z • x 5 + (1 - z) • x 4 - (u • x 0 + (1 - u) • x 3) = t • w
        rw [e0, e4, e5, W.hA, hw, view, z', hz]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g
        match_scalars
        all_goals first
          | ring1
          | linear_combination sum
          | (rw [hu, ht]; field_simp)
      have h := quad_front (injective Wr) (by decide) ho hL z0 z1 u0 u1 t0 cross
      change max ⟪x 0, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 4, w⟫ at h
      have h04 := (le_min_iff.1 (max_le_iff.1 h).1).2
      exact rise h04
    · -- the outline `5 0 4 3 2`
      have side : m - b * s1 < l * R + ε := by
        have := add_pos (mul_pos ε0 R0) ε0
        rw [hl]; linarith
      have p2 : 0 < ⟪U 2, w⟫ := by
        rw [hw]; refine view_pos Vl.u2 ?_
        rw [neg_mul, div_mul_cancel₀ _ bb, hQ]; linarith
      have ho : HasOutline x w ![5, 0, 4, 3, 2] := by
        refine outline_of Wr w0 _ ![4, 4, 3, 2, 2] ![0, 9, 8, 7, 1] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
        · fin_cases j
          exacts [p4, p4, p3, p2, p2]
        · fin_cases j
          exacts [p0, p9, p8, p7, p1]
      have mQ : m ≤ Q := by rw [hQ]; linarith
      have bac : 0 < b + a * c := add_pos b0 (mul_pos a0 c0)
      obtain ⟨E, hE⟩ : ∃ E, E = Q * (b + a * c) - b * m + a * b * k := ⟨_, rfl⟩
      have Em : a * (k * b + m * c) ≤ E := by
        have := mul_le_mul_of_nonneg_right mQ bac.le
        rw [hE]; linarith
      have num : 0 < k * b + m * c := add_pos (mul_pos k0 b0) (mul_pos m0 c0)
      have E0 : 0 < E := (mul_pos a0 num).trans_le Em
      obtain ⟨t, ht⟩ : ∃ t, t = (k * b + m * c) / E := ⟨_, rfl⟩
      have t0 : 0 < t := ht ▸ div_pos num E0
      have at1 : a * t ≤ 1 := by rw [ht, mul_div_assoc', div_le_one E0]; exact Em
      obtain ⟨n, hn⟩ : ∃ n, n = (t * b + c) / (b + a * c) := ⟨_, rfl⟩
      have n0' : 0 < n := hn ▸ div_pos (add_pos (mul_pos t0 b0) c0) bac
      have en : n * (b + a * c) = t * b + c := by rw [hn, div_mul_cancel₀ _ bac.ne']
      have an1 : a * n ≤ 1 := by
        rw [hn, mul_div_assoc', div_le_one bac]
        have := mul_le_mul_of_nonneg_right at1 b0.le
        linarith
      obtain ⟨u, hu⟩ : ∃ u, u = 1 - a * n := ⟨_, rfl⟩
      have u0 : 0 ≤ u := by linarith
      have u1 : 0 ≤ 1 - u := by rw [hu, sub_sub_cancel]; exact (mul_pos a0 n0').le
      have eg : u * k + n * m = t * Q := by
        have tE : t * E = k * b + m * c := by rw [ht, div_mul_cancel₀ _ E0.ne']
        have h : (b + a * c) * (u * k + n * m - t * Q) = 0 := by
          rw [hu]; linear_combination (m - a * k) * en - tE + t * hE
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left bac.ne')
      obtain ⟨z, hz⟩ : ∃ z, z = u * J + n + t * l := ⟨_, rfl⟩
      have z0 : 0 ≤ z := hz ▸ add_nonneg (add_nonneg (mul_nonneg u0 J0.le) n0'.le) (mul_pos t0 l0).le
      have z1 : z ≤ 1 := by
        have h : R * z + t * ε = u * R + n * (R + (m - b * s1)) := by
          rw [hz]; linear_combination -eg - t * hQ + s1 * en - s1 * c * hu - u * eR
        have h1 : R + (m - b * s1) ≤ a * R := by
          have h2 := mul_nonneg (show 0 ≤ a - 1 by linarith) (sub_pos.2 R1).le
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 n0'.le
        have h3 := mul_pos t0 ε0
        have h4 : R * z ≤ R * 1 := by
          have e : u * R + n * (a * R) = R * 1 := by rw [hu]; ring
          linarith
        exact le_of_mul_le_mul_left h4 R0
      have mem1 : z • x 5 + (1 - z) • x 3 ∈ segment ℝ (x (![5, 0, 4, 3, 2] 0)) (x (![5, 0, 4, 3, 2] 3)) :=
        ⟨z, 1 - z, z0, sub_nonneg.2 z1, by ring, rfl⟩
      have mem2 : u • x 0 + (1 - u) • x 2 ∈ segment ℝ (x (![5, 0, 4, 3, 2] 1)) (x (![5, 0, 4, 3, 2] 4)) :=
        ⟨u, 1 - u, u0, u1, by ring, rfl⟩
      have cross : z • x 5 + (1 - z) • x 3 - (u • x 0 + (1 - u) • x 2) = t • w := by
        have en' : (1 - u) / a = n := by rw [hu, sub_sub_cancel, mul_div_cancel_left₀ _ a0.ne']
        have e2' : (1 - u) • x 2 = (1 - u) • x 3 + n • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
          conv_lhs => rw [e2, eC, smul_add, smul_smul, ← div_eq_mul_inv, en']
        rw [e2', e0, e5, W.hA, hw, view, hz]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g
        match_scalars
        all_goals first
          | ring1
          | (rw [hu]; linear_combination en)
          | linear_combination -eg
      obtain ⟨D, hD⟩ : ∃ D, D = k * (a + b - 1) + m * (c + J - 1) := ⟨_, rfl⟩
      have D0 : 0 < D := by
        have h1 := mul_pos k0 (show 0 < a + b - 1 by linarith [W.bge])
        have h2 := mul_nonneg m0.le (show 0 ≤ c + J - 1 by linarith)
        linarith
      have D1 := D0.ne'
      have qa : k * a / D - (k - J * m) / D ≤ 1 := by
        rw [← sub_div, div_le_one D0, hD]
        have h1 := mul_nonneg m0.le (sub_pos.2 c1).le
        have h2 := mul_pos k0 b0
        linarith
      have rel : ((m * c + b * k) / D) • x (![5, 0, 4, 3, 2] 2) + (k * a / D) • x (![5, 0, 4, 3, 2] 4) =
          ((k - J * m) / D) • x (![5, 0, 4, 3, 2] 0) + (m / D) • x (![5, 0, 4, 3, 2] 1) + x (![5, 0, 4, 3, 2] 3) := by
        change ((m * c + b * k) / D) • x 4 + (k * a / D) • x 2 = ((k - J * m) / D) • x 5 + (m / D) • x 0 + x 3
        rw [e4, e2, e5, e0, eC, W.hA]
        generalize x 5 - x 3 = p
        generalize x 4 - x 3 = e
        generalize x 6 - x 3 = g
        have a1 := a0.ne'
        match_scalars
        all_goals first
          | (field_simp; done)
          | (field_simp; linear_combination -hD)
          | (field_simp; ring1)
      have P := pentagonalOutlineInequalities 7 x ![5, 0, 4, 3, 2] ((k - J * m) / D) (m / D) ((m * c + b * k) / D) (k * a / D) (by decide)
        (div_nonneg (sub_pos.2 W.km).le D0.le) (div_nonneg m0.le D0.le) (by field_simp; linear_combination -hD) rel hL
      have h := (P _ (.inr (.inl ⟨qa, rfl⟩))).1 w ⟨ho, _, mem1, _, mem2, t, t0, cross⟩
      change 0 < ⟪w, x 4 - x 0⟫ at h
      exact h.le
  have c : Continuous fun ε => view x (al + ε) b (-(b * s1 + (al + ε) * R + ε)) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  simpa using limit c all

end SweepThroughAFace

end MinimalityExtra
