module

public import MinimalityExtra
public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.ApexEdgeHeights

/-!
# Two quadrilateral views of a bipyramid over a pentagon: the proofs

- `values`: the values of the face normals on a view.
- `front56`: the outline `1 5 4 6` in the views next to the ring edge `34`.
- `cone`, `edge_rows`: the rows of the closed cone `e + z g`.
- `front02`: the outline `0 5 2 6` in the views next to `p - t e + γ g`.
- `plane_main`, `tilted_main`: the two theorems for one solid.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace RingEdgeViews

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit injective quad_front continuous_view view_pos view_neg ne_zero_of_pos rise)
open SweepThroughAFace (ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N t z : ℝ}

/-- The values of the face normals on a view, with the numbers `G`, `N` given by their equations. -/
private theorem values (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) :
    ∃ R H s0 : ℝ, 1 < R ∧ (1 - i) * R = f - d * s1 ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
      ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), by field_simp⟩
  obtain ⟨R1, -, H, s0, G', N', A2, B2, Vs, -⟩ := OneLabel.faces W es hR
  have eG : G' = G := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    have h1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have e : x 1 - x 5 = view x i (-d) f - view x 1 0 0 := by
      have e : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i - d * ((m * G' + 1 - a) / b) + f * G' - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (b * f - d * m) * (G' - G) = 0 := by
      field_simp at h3
      linear_combination h3 - hG
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left L0.ne')
  have eN : N' = N := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : ⟪V 1, x 1 - x 6⟫ = 0 := on W.b1 1 6
    have e : x 1 - x 6 = view x i (-d) f - view x 0 0 1 := by
      have e : x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i * N' - d * ((N' + m - a) / b) + f - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (i * b - d) * (N' - N) = 0 := by
      field_simp at h3
      linear_combination h3 - hN
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_pos.2 di).ne')
  subst eG eN
  exact ⟨R, H, s0, R1, hR, A2, B2, Vs⟩

/-- The outline `1 5 4 6`: in a view `α p + e + β g` with `α, β ≥ 0` which shows it, `5` and `6` are at least as high as `1` and `4`. -/
private theorem front56 (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (fi : 1 < i + f) (f0 : 0 < f) (fd : f < 1 - i + d)
    {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (p0 : 0 < ⟪U 0, view x α 1 β⟫) (p1 : ⟪U 1, view x α 1 β⟫ < 0) (p3 : ⟪U 3, view x α 1 β⟫ < 0) (p4 : 0 < ⟪U 4, view x α 1 β⟫)
    (p5 : 0 < ⟪V 0, view x α 1 β⟫) (p6 : ⟪V 1, view x α 1 β⟫ < 0) (p8 : ⟪V 3, view x α 1 β⟫ < 0) (p9 : 0 < ⟪V 4, view x α 1 β⟫) :
    0 ≤ ⟪view x α 1 β, x 5 - x 1⟫ ∧ 0 ≤ ⟪view x α 1 β, x 6 - x 1⟫ ∧ 0 ≤ ⟪view x α 1 β, x 5 - x 4⟫ ∧ 0 ≤ ⟪view x α 1 β, x 6 - x 4⟫ := by
  obtain ⟨-, -, -, -, i0, -, -, -⟩ := W.pos
  have d0 := W.d0
  have ho : HasOutline x (view x α 1 β) ![1, 5, 4, 6] := by
    refine outline_of W (ne_zero_of_pos p0) _ ![0, 4, 9, 5] ![1, 3, 8, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p0, p4, p9, p5]
    · fin_cases j
      exacts [p1, p3, p8, p6]
  obtain ⟨D, hD⟩ : ∃ D, D = i + f + (1 + d) * (α + β) := ⟨_, rfl⟩
  have D0 : 0 < D := by
    have := mul_nonneg (add_pos one_pos d0).le (add_nonneg α0 β0)
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + (α + β)) / D := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ t, t = (1 + d - i - f) / D := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl ▸ (div_pos (by linarith) D0).le
  have l1 : l ≤ 1 := by
    rw [hl, div_le_one D0]
    linarith [mul_nonneg d0.le (add_nonneg α0 β0)]
  have τ0 : 0 < τ := hτ ▸ div_pos (by linarith) D0
  have m0 : 0 ≤ l * i + τ * α := add_nonneg (mul_nonneg l0 i0.le) (mul_nonneg τ0.le α0)
  have m1 : l * i + τ * α ≤ 1 := by
    have e : 1 - (l * i + τ * α) = l * f + τ * β := by
      rw [hl, hτ]; field_simp; rw [hD]; ring
    linarith [mul_nonneg l0 f0.le, mul_nonneg τ0.le β0]
  have cross : (l * i + τ * α) • x (![1, 5, 4, 6] 1) + (1 - (l * i + τ * α)) • x (![1, 5, 4, 6] 3) -
      (l • x (![1, 5, 4, 6] 0) + (1 - l) • x (![1, 5, 4, 6] 2)) = τ • view x α 1 β := by
    change (l * i + τ * α) • x 5 + (1 - (l * i + τ * α)) • x 6 - (l • x 1 + (1 - l) • x 4) = τ • view x α 1 β
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    rw [e1, e4, e5, e6, W.hB]
    simp only [view]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    have D0' := D0.ne'
    match_scalars
    all_goals
      rw [hl, hτ]
      field_simp
      first
        | done
        | ring1
        | (rw [hD]; ring1)
  have h := quad_front (injective W) (by decide) ho hL m0 m1 l0 l1 τ0 cross
  change max ⟪x 1, view x α 1 β⟫ ⟪x 4, view x α 1 β⟫ ≤ min ⟪x 5, view x α 1 β⟫ ⟪x 6, view x α 1 β⟫ at h
  obtain ⟨h1, h4⟩ := max_le_iff.1 h
  obtain ⟨h15, h16⟩ := le_min_iff.1 h1
  obtain ⟨h45, h46⟩ := le_min_iff.1 h4
  exact ⟨rise h15, rise h16, rise h45, rise h46⟩

private theorem mix {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (δ0 : 0 < δ) (δ1 : δ < 1) : 0 < (1 - δ) * p + δ * q :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 δ1).le hp) (mul_pos δ0 hq)

/-- The rows of the closed cone of the views `e + z g`. -/
private theorem cone (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (un : m * G < a - 1) (vn : N + m < a) (fd : f < 1 - i + d) (z0 : 0 ≤ z) (zu : (m * G + 1 - a) / b + G * z ≤ 0)
    (zv : (N + m - a) / b + z ≤ 0) (zF : 0 ≤ 1 + (1 - J - c) / k * z) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪view x 0 1 z, x 5 - x 1⟫ ∧ 0 ≤ ⟪view x 0 1 z, x 6 - x 1⟫ ∧ 0 ≤ ⟪view x 0 1 z, x 5 - x 4⟫ ∧ 0 ≤ ⟪view x 0 1 z, x 6 - x 4⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨R, H, s0, R1, hR, -, -, Vs⟩ := values W es hG hN
  have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
  have fi : 1 < i + f := by
    have := mul_lt_mul_of_pos_left R1 j0
    linarith [mul_nonneg d0.le s10]
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have s0p : 0 < s0 := s10.trans_lt Vs.ss
  have R0 : 0 < R := one_pos.trans R1
  have u0 : (m * G + 1 - a) / b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  have v0 : (N + m - a) / b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  -- a strict view `ε p + e + y g`
  obtain ⟨y, y0, y1, y2, y3⟩ : ∃ y : ℝ, 0 < y ∧ (m * G + 1 - a) / b + G * y < 0 ∧ (N + m - a) / b + y < 0 ∧ 0 < 1 + (1 - J - c) / k * y := by
    have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < -((m * G + 1 - a) / b + G * y) := small (by fun_prop) (by simpa using u0)
    have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < -((N + m - a) / b + y) := small (by fun_prop) (by simpa using v0)
    have h3 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < 1 + (1 - J - c) / k * y := small (by fun_prop) (by simp)
    obtain ⟨y, k1, k2, k3, k4⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
    exact ⟨y, k4, neg_pos.1 k1, neg_pos.1 k2, k3⟩
  obtain ⟨ε, ε0, q0, q1, q4, q5, q6, q9⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < R * ε + s1 + y ∧ ε + (m * G + 1 - a) / b + G * y < 0 ∧
      0 < ε + 1 + (1 - J - c) / k * y ∧ 0 < H * ε + s0 + y ∧ N * ε + (N + m - a) / b + y < 0 ∧ 0 < (1 - c - k) / J * ε + 1 + y := by
    have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * ε + s1 + y := small (by fun_prop) (by simpa using add_pos_of_nonneg_of_pos s10 y0)
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(ε + (m * G + 1 - a) / b + G * y) := small (by fun_prop) (by simp only [zero_add]; linarith)
    have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε + 1 + (1 - J - c) / k * y := small (by fun_prop) (by simpa using y3)
    have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * ε + s0 + y := small (by fun_prop) (by simpa using add_pos s0p y0)
    have h6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(N * ε + (N + m - a) / b + y) := small (by fun_prop) (by simp only [mul_zero, zero_add]; linarith)
    have h9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - c - k) / J * ε + 1 + y := small (by fun_prop) (by simp only [mul_zero, zero_add]; linarith)
    obtain ⟨ε, k0', k1, k4, k5, k6, k9, ke⟩ := (h0.and (h1.and (h4.and (h5.and (h6.and (h9.and self_mem_nhdsWithin)))))).exists
    exact ⟨ε, ke, k0', neg_pos.1 k1, k4, k5, neg_pos.1 k6, k9⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun δ => view x (δ * ε) 1 ((1 - δ) * z + δ * y) := ⟨_, rfl⟩
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪w δ, x 5 - x 1⟫ ∧ 0 ≤ ⟪w δ, x 6 - x 1⟫ ∧ 0 ≤ ⟪w δ, x 5 - x 4⟫ ∧ 0 ≤ ⟪w δ, x 6 - x 4⟫ := by
    have small1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < 1 - δ := small (by fun_prop) (by norm_num)
    filter_upwards [small1, self_mem_nhdsWithin] with δ h1 (δ0 : 0 < δ)
    have δ1 : δ < 1 := by linarith
    simp only [hw]
    refine front56 W hL fi f0 fd (mul_pos δ0 ε0).le (add_nonneg (mul_nonneg h1.le z0) (mul_pos δ0 y0).le)
      (view_pos Vs.u0 ?_) (view_neg Vs.u1 ?_) (view_neg Vs.u3 ?_) (view_pos Vs.u4 ?_)
      (view_pos Vs.v0 ?_) (view_neg Vs.v1 ?_) (view_neg Vs.v3 ?_) (view_pos Vs.v4 ?_)
    · have := mix (add_nonneg s10 z0) q0 δ0 δ1
      linear_combination this
    · have := mix (neg_nonneg.2 zu) (neg_pos.2 q1) δ0 δ1
      linear_combination this
    · have := mix z0 y0 δ0 δ1
      linear_combination this
    · have := mix zF q4 δ0 δ1
      linear_combination this
    · have := mix (add_nonneg s0p.le z0) q5 δ0 δ1
      linear_combination this
    · have := mix (neg_nonneg.2 zv) (neg_pos.2 q6) δ0 δ1
      linear_combination this
    · linarith [mul_pos δ0 ε0]
    · have := mix (add_nonneg zero_le_one z0) q9 δ0 δ1
      linear_combination this
  have cw : Continuous w := by
    rw [hw]; exact continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have e0 : w 0 = view x 0 1 z := by simp [hw]
  rw [← e0]
  exact ⟨limit cw (all.mono fun _ h => h.1), limit cw (all.mono fun _ h => h.2.1), limit cw (all.mono fun _ h => h.2.2.1),
    limit cw (all.mono fun _ h => h.2.2.2)⟩

/-- The view `e`: there `5` and `6` are at least as high as `4`. -/
private theorem edge_rows (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (un : m * G < a - 1) (vn : N + m < a) (fd : f < 1 - i + d) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 4 - x 3, x 4 - x 3⟫ ≤ ⟪x 4 - x 3, x 5 - x 3⟫ ∧ ⟪x 4 - x 3, x 4 - x 3⟫ ≤ ⟪x 4 - x 3, x 6 - x 3⟫ := by
  have b0 := W.pos.2.1
  obtain ⟨-, -, h5, h6⟩ := cone W es s10 hG hN un vn fd le_rfl
    (by rw [mul_zero, add_zero]; exact (div_neg_of_neg_of_pos (by linarith) b0).le)
    (by rw [add_zero]; exact (div_neg_of_neg_of_pos (by linarith) b0).le) (by simp) hL
  have e : view x 0 1 0 = x 4 - x 3 := by simp [view]
  have s : ∀ q : Fin 7, x q - x 4 = (x q - x 3) - (x 4 - x 3) := fun q => (sub_sub_sub_cancel_right _ _ _).symm
  rw [e, s, inner_sub_right, sub_nonneg] at h5 h6
  exact ⟨h5, h6⟩

/-- The outline `0 5 2 6` near `p - t e + γ g`: there `5` and `6` are at least as high as `0`. -/
private theorem front02 (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (front : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (Jk : 1 ≤ J + k) {γ : ℝ} (t0 : 0 < t) (γ0 : 0 < γ) (nu0 : 0 < b * (1 + γ) + t * (a - 1 - m))
    (p0 : 0 < ⟪U 0, view x 1 (-t) γ⟫) (p1 : 0 < ⟪U 1, view x 1 (-t) γ⟫) (p2 : ⟪U 2, view x 1 (-t) γ⟫ < 0) (p4 : ⟪U 4, view x 1 (-t) γ⟫ < 0)
    (p5 : 0 < ⟪V 0, view x 1 (-t) γ⟫) (p6 : 0 < ⟪V 1, view x 1 (-t) γ⟫) (p7 : ⟪V 2, view x 1 (-t) γ⟫ < 0) (p9 : ⟪V 4, view x 1 (-t) γ⟫ < 0) :
    0 ≤ ⟪view x 1 (-t) γ, x 5 - x 0⟫ ∧ 0 ≤ ⟪view x 1 (-t) γ, x 6 - x 0⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have aa : a ≠ 0 := a0.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = c * (a - 1 - m) + b * (1 - J - k) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; linarith
  have s1' : 0 < 1 + γ := by linarith
  obtain ⟨D, hD⟩ : ∃ q : ℝ, q = (a * c + b) * (1 + γ) + t * (a * (J + k) - 1 - m) := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ q : ℝ, q = b * (1 + γ) + t * (a - 1 - m) := ⟨_, rfl⟩
  have N1 : 0 < nu := hnu ▸ nu0
  have N2 : 0 < D - nu := by
    have e : D - nu = a * c * (1 + γ) + t * a * (J + k - 1) := by rw [hD, hnu]; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos a0 c0) s1') (mul_nonneg (mul_pos t0 a0).le (by linarith))
  have D0 : 0 < D := by linarith
  obtain ⟨lm, hlm⟩ : ∃ q : ℝ, q = a * J * nu + (D - nu) + a * X := ⟨_, rfl⟩
  have L1 : 0 < lm := by
    rw [hlm]
    exact add_pos (add_pos (mul_pos (mul_pos a0 J0) N1) N2) (mul_pos a0 X0)
  have L2 : 0 < a * D - lm := by
    have e : a * D - lm = a * k * nu + m * (D - nu) + a * X * γ := by rw [hlm, hD, hnu, hX]; ring
    rw [e]
    exact add_pos (add_pos (mul_pos (mul_pos a0 k0) N1) (mul_pos m0 N2)) (mul_pos (mul_pos a0 X0) γ0)
  obtain ⟨v, hv⟩ : ∃ v, v = view x 1 (-t) γ := ⟨_, rfl⟩
  rw [← hv] at p0 p1 p2 p4 p5 p6 p7 p9 ⊢
  have ho : HasOutline x v ![0, 5, 2, 6] := by
    refine outline_of W (ne_zero_of_pos p0) _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p0, p1, p6, p5]
    · fin_cases j
      exacts [p4, p2, p7, p9]
  obtain ⟨u, hu⟩ : ∃ u, u = nu / D := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ t, t = X / D := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = lm / (a * D) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ (div_pos N1 D0).le
  have u1 : u ≤ 1 := by rw [hu, div_le_one D0]; linarith
  have τ0 : 0 < τ := hτ ▸ div_pos X0 D0
  have l0 : 0 ≤ l := hl ▸ (div_pos L1 (mul_pos a0 D0)).le
  have l1 : l ≤ 1 := by rw [hl, div_le_one (mul_pos a0 D0)]; linarith
  have cross : l • x (![0, 5, 2, 6] 1) + (1 - l) • x (![0, 5, 2, 6] 3) - (u • x (![0, 5, 2, 6] 0) + (1 - u) • x (![0, 5, 2, 6] 2)) = τ • v := by
    change l • x 5 + (1 - l) • x 6 - (u • x 0 + (1 - u) • x 2) = τ • v
    have e0 : x 0 = x 3 + (x 0 - x 3) := by abel
    have e2 : x 2 = x 3 + a⁻¹ • (a • (x 2 - x 3)) := by rw [inv_smul_smul₀ aa]; abel
    have e2' : a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by rw [W.hm]; module
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    rw [e0, e2, e2', e5, e6, W.hA, hv]
    simp only [view]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    have q0 : D ≠ 0 := D0.ne'
    simp only [hl, hu, hτ, hlm]
    match_scalars
    all_goals
      field_simp
      simp only [hnu, hD, hX]
      ring
  have h := quad_front (injective W) (by decide) ho hL l0 l1 u0 u1 τ0 cross
  change max ⟪x 0, v⟫ ⟪x 2, v⟫ ≤ min ⟪x 5, v⟫ ⟪x 6, v⟫ at h
  obtain ⟨h0, -⟩ := max_le_iff.1 h
  obtain ⟨h05, h06⟩ := le_min_iff.1 h0
  exact ⟨rise h05, rise h06⟩

/-- The theorem with a view in the plane of the face `235`, for the solid itself. -/
private theorem plane_main (W : Ring x U V a b m i d f J c k) {F I : ℝ} (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 ≤ s1)
    (hF : k * F = 1 - J - c) (hI : J * I = 1 - c - k) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (un : m * G < a - 1) (vn : N + m < a) (fd : f < 1 - i + d)
    (front : b * (J + c + k - 1) < c * (a - 1 + b - m)) (t0 : 0 < t) (t1 : t ≤ 1) (tb : t < b)
    (sF : 1 - t + F * (t * (m / b)) < 0) (sI : I + t * (m / b - 1) < 0) (sH : 0 < H + t * (m / b - s0))
    (sN : 0 < (b - t) * N + t * a) (k1 : 1 - J ≤ k) (k2 : k ≤ 1 + J * (t * (m / b))) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨R, H', s0', R1, -, A2, B2, Vs⟩ := values W es hG hN
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  have eH : H' = H := by
    have h : (J * d + c * i) * (H' - H) = 0 := by linear_combination d * A2 + c * B2 - d * e1 - c * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
  have es0 : s0' = s0 := by
    have h : c * (s0' - s0) = 0 := by rw [eH] at A2; linear_combination A2 - e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
  rw [eH, es0] at Vs
  have eF : (1 - J - c) / k = F := by rw [div_eq_iff k0.ne', ← hF, mul_comm]
  have eI : (1 - c - k) / J = I := by rw [div_eq_iff J0.ne', ← hI, mul_comm]
  have R0 : 0 < R := one_pos.trans R1
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  rw [← hr] at sF sI sH k2
  have tr0 : 0 < t * r := mul_pos t0 r0
  have rb : r * b = m := by rw [hr]; exact div_mul_cancel₀ _ bb
  have s11 : s1 < 1 := Vs.ss.trans Vs.s01
  have hR1 : 0 < R - t * s1 := by
    have := mul_le_mul t1 s11.le s10 zero_le_one
    linarith
  have eU : (m * G + 1 - a) / b * -t + G * (t * r) = t * (a - 1) / b := by
    rw [hr]; field_simp; ring
  have eV : (N + m - a) / b * -t + t * r = ((b - t) * N + t * a) / b - N := by
    rw [hr]; field_simp; ring
  have hU1 : 0 < 1 + t * (a - 1) / b := by
    have e : 1 + t * (a - 1) / b = (b - t + t * a) / b := by field_simp; ring
    rw [e]
    exact div_pos (add_pos (sub_pos.2 tb) (mul_pos t0 a0)) b0
  have eV2 : -1 - -t / b < 0 := by
    have e : -1 - -t / b = -((b - t) / b) := by field_simp; ring
    rw [e]; exact neg_neg_of_pos (div_pos (sub_pos.2 tb) b0)
  have nu0 : 0 < b * (1 + t * r) + t * (a - 1 - m) := by
    have e : b * (1 + t * r) + t * (a - 1 - m) = b - t + t * a := by linear_combination t * rb
    rw [e]; exact add_pos (sub_pos.2 tb) (mul_pos t0 a0)
  -- the rows in the views next to `w`
  have all : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x 1 (-t) (t * r + κ), x 5 - x 0⟫ ∧ 0 ≤ ⟪view x 1 (-t) (t * r + κ), x 6 - x 0⟫ := by
    have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < 1 + t * (a - 1) / b + G * κ := small (by fun_prop) (by simpa using hU1)
    have h4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < -(1 - t + F * (t * r + κ)) := small (by fun_prop) (by simp only [add_zero]; linarith)
    have h9 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < -(I - t + t * r + κ) := small (by fun_prop) (by simp only [add_zero]; linarith)
    filter_upwards [h1, h4, h9, self_mem_nhdsWithin] with κ q1 q4 q9 (κ0 : 0 < κ)
    have nu : 0 < b * (1 + (t * r + κ)) + t * (a - 1 - m) := by linarith [mul_pos b0 κ0]
    refine front02 W hL front (by linarith) t0 (add_pos tr0 κ0) nu (view_pos Vs.u0 ?_) (view_pos Vs.u1 ?_) (view_neg Vs.u2 ?_)
      (view_neg Vs.u4 ?_) (view_pos Vs.v0 ?_) (view_pos Vs.v1 ?_) (view_neg Vs.v2 ?_) (view_neg Vs.v4 ?_)
    · linarith
    · linear_combination q1 - eU
    · have e : -(m / b) * -t - (t * r + κ) = -κ := by rw [hr]; ring
      rw [e]; exact neg_neg_of_pos κ0
    · rw [eF]; linarith
    · linarith
    · have := add_pos (div_pos sN b0) κ0
      linear_combination this - eV
    · exact eV2
    · rw [eI]; linarith
  have cw : Continuous fun κ => view x 1 (-t) (t * r + κ) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h5 := limit cw (all.mono fun _ h => h.1)
  have h6 := limit cw (all.mono fun _ h => h.2)
  simp only [add_zero] at h5 h6
  -- the weighted sum
  obtain ⟨ee1, ee2⟩ := edge_rows W es s10 hG hN un vn fd hL
  have ee0 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨w, hw⟩ : ∃ w, w = view x 1 (-t) (t * r) := ⟨_, rfl⟩
  rw [← hw] at h5 h6
  have we : 0 < ⟪w, x 4 - x 3⟫ := by
    have e : ⟪w, x 4 - x 3⟫ = ⟪x 4 - x 3, x 5 - x 3⟫ - t * ⟪x 4 - x 3, x 4 - x 3⟫ + t * r * ⟪x 4 - x 3, x 6 - x 3⟫ := by
      rw [real_inner_comm, hw, inner_view]; ring
    have h1 := mul_le_mul_of_nonneg_left ee2 tr0.le
    have h2 := mul_le_mul_of_nonneg_right t1 ee0.le
    have h3 := mul_pos tr0 ee0
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ * (1 + t * r) = 1 - J - k := ⟨(1 - J - k) / (1 + t * r), div_mul_cancel₀ _ (by positivity)⟩
  have P : 0 < 1 + t * r := by positivity
  have δ0 : δ ≤ 0 := by
    have h : δ * (1 + t * r) ≤ 0 * (1 + t * r) := by rw [zero_mul, hδ]; linarith
    exact le_of_mul_le_mul_right h P
  have l0 : 0 ≤ J + δ := by
    have h : 0 * (1 + t * r) ≤ (J + δ) * (1 + t * r) := by
      have e : (J + δ) * (1 + t * r) = 1 + J * (t * r) - k := by linear_combination hδ
      rw [zero_mul, e]; linarith
    exact le_of_mul_le_mul_right h P
  have l1 : 0 ≤ 1 - (J + δ) := by linarith
  have vec : (J + δ) • ((x 5 - x 3) - (x 0 - x 3)) + (1 - (J + δ)) • ((x 6 - x 3) - (x 0 - x 3)) = δ • w + (δ * t - c) • (x 4 - x 3) := by
    have eg : 1 - (J + δ) - k = δ * (t * r) := by linear_combination -hδ
    rw [W.hA, hw]
    simp only [view]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars
    · ring
    · ring
    · linear_combination eg
  have s : ∀ q : Fin 7, x q - x 0 = (x q - x 3) - (x 0 - x 3) := fun q => (sub_sub_sub_cancel_right _ _ _).symm
  rw [s] at h5 h6
  have key := congrArg (fun v => ⟪w, v⟫) vec
  simp only [inner_add_right, real_inner_smul_right] at key
  have n1 := add_nonneg (mul_nonneg l0 h5) (mul_nonneg l1 h6)
  have n2 := mul_nonpos_of_nonpos_of_nonneg δ0 (real_inner_self_nonneg (x := w))
  have n3 : (δ * t - c) * ⟪w, x 4 - x 3⟫ < 0 :=
    mul_neg_of_neg_of_pos (by linarith [mul_nonpos_of_nonpos_of_nonneg δ0 t0.le]) we
  linarith

/-- The theorem with a tilted view, for the solid itself. -/
private theorem tilted_main (W : Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : b * s1 < m)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a))
    (un : m * G < a - 1) (vn : N + m < a) (fd : f < 1 - i + d) (K0 : 0 < b * (1 - i) - d * (a - 1))
    (z0 : 0 ≤ z) (zu : (m * G + 1 - a) / b + G * z ≤ 0) (zv : (N + m - a) / b + z ≤ 0) (zF : 0 ≤ 1 + (1 - J - c) / k * z)
    (test : ((1 - i + d) * s0 + z * (1 - i)) * (m - b * s1) + z * d * s1 * (a - 1) < f * (s1 + z) * (a - 1)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have j0 : 0 < 1 - i := by linarith [W.iJ, W.J1]
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * (N + m - a) = b * (1 - f - i * (a - m)) := by linear_combination hN
    have h1 : b * (1 - f - i * (a - m)) < 0 := e ▸ mul_neg_of_pos_of_neg (sub_pos.2 di) (by linarith)
    have h2 := neg_of_mul_neg_right h1 b0.le
    linarith [mul_pos (sub_pos.2 di) s10]
  have β0 : 0 < a - 1 := by
    have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ K0) L0.le
    exact (mul_pos m0 G0).trans un
  have ee0 : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have gg0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ gg0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ X, ⟪x 2 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ gg0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ X, ⟪x 4 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ gg0.ne').symm⟩
  obtain ⟨X0, Xm, -, -, s1S, Ss, ep⟩ := ApexEdgeHeights.heights W ⟨e1, e2, es, s10, mb, v1, K0⟩ hL hX hZ hS
  have s0p : 0 < s0 := s10.trans_le (s1S.trans Ss)
  obtain ⟨ee1, -⟩ := edge_rows W es s10.le hG hN un vn fd hL
  have row := (cone W es s10.le hG hN un vn fd z0 zu zv zF hL).1
  obtain ⟨gg, hgg⟩ : ∃ y, y = ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ y, y = ⟪x 4 - x 3, x 4 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ y, y = ⟪x 4 - x 3, x 5 - x 3⟫ := ⟨_, rfl⟩
  rw [← hgg] at gg0 hX hS
  rw [hX, ← mul_assoc, ← hP] at ep
  rw [← hE, ← hP] at ee1
  have er : ⟪view x 0 1 z, x 5 - x 1⟫ = (1 - i) * P + d * E - f * (S * gg) + z * ((1 - i) * (X * gg) + d * (S * gg) - f * gg) := by
    have e : x 5 - x 1 = (x 5 - x 3) - (x 1 - x 3) := (sub_sub_sub_cancel_right _ _ _).symm
    have v : view x 0 1 z = (x 4 - x 3) + z • (x 6 - x 3) := by simp [view]
    have c1 : ⟪x 6 - x 3, x 4 - x 3⟫ = S * gg := by rw [real_inner_comm, hS]
    have c2 : ⟪x 6 - x 3, x 5 - x 3⟫ = X * gg := by rw [real_inner_comm, hX]
    rw [e, W.hB, v]
    generalize x 5 - x 3 = p at hP c2 ⊢
    generalize x 4 - x 3 = e at hE hP hS c1 ⊢
    generalize x 6 - x 3 = g at hgg hS c1 c2 ⊢
    simp only [inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [c1, c2, ← hE, ← hP, hS, ← hgg]
    ring
  rw [er] at row
  have PX : P ≤ s0 * X * gg :=
    ep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Ss X0) gg0.le)
  have h1 : f * (S + z) ≤ (1 - i + d) * s0 * X + z * ((1 - i) * X + d * S) := by
    refine le_of_mul_le_mul_right ?_ gg0
    have h2 := mul_le_mul_of_nonneg_left (ee1.trans PX) d0.le
    have h3 := mul_le_mul_of_nonneg_left PX j0.le
    linarith
  have co : 0 ≤ (1 - i + d) * s0 + z * (1 - i) :=
    add_nonneg (mul_pos (add_pos j0 d0) s0p).le (mul_nonneg z0 j0.le)
  have h4 := mul_le_mul_of_nonneg_left Xm co
  have h5 := mul_le_mul_of_nonneg_left h1 β0.le
  have slope : 0 ≤ f * (a - 1) + ((1 - i + d) * s0 + z * (1 - i)) * b - z * d * (a - 1) := by
    have e : f * (a - 1) + ((1 - i + d) * s0 + z * (1 - i)) * b - z * d * (a - 1) =
        f * (a - 1) + (1 - i + d) * s0 * b + z * (b * (1 - i) - d * (a - 1)) := by ring
    rw [e]
    exact add_nonneg (add_nonneg (mul_pos f0 β0).le (mul_pos (mul_pos (add_pos j0 d0) s0p) b0).le) (mul_nonneg z0 K0.le)
  have h6 := mul_nonneg slope (sub_nonneg.2 s1S)
  linarith

end RingEdgeViews

open RingEdgeViews StoppedWall SweepThroughAFace in
theorem bipyramidApicesAreAboveInTheViewsAlongARingEdge : BipyramidApicesAreAboveInTheViewsAlongARingEdge := by
  intro x U V a b m i d f J c k s1 G N z U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es s10 hG hN un vn fd z0 zu zv zF hL
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  have e : view x 0 1 z = (x 4 - x 3) + z • (x 6 - x 3) := by simp [view]
  rw [← e]
  exact cone W es s10 hG hN un vn fd z0 zu zv zF hL

open RingEdgeViews StoppedWall in
theorem bipyramidWithAQuadrilateralViewInAFacePlaneIsLocallyRupert : BipyramidWithAQuadrilateralViewInAFacePlaneIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 F I G N t U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 hF hI hG hN un vn fd front
    t0 t1 tb sF sI sH sN k1 k2 A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact plane_main (W.map A) e1 e2 es s10 hF hI hG hN un vn fd front t0 t1 tb sF sI sH sN k1 k2

open RingEdgeViews StoppedWall in
theorem bipyramidWithAViewTiltedFromARingEdgeIsLocallyRupert : BipyramidWithAViewTiltedFromARingEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 G N z U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 e1 e2 es s10 mb hG hN un vn fd K0 z0 zu zv zF test A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact tilted_main (W.map A) e1 e2 es s10 mb hG hN un vn fd K0 z0 zu zv zF test

/-- The inequalities of `BipyramidWithAQuadrilateralViewInAFacePlaneIsLocallyRupert` can hold together. -/
example : let J : ℝ := 8/9; let c : ℝ := 10/9; let k : ℝ := 2/9; let i : ℝ := 7/9; let d : ℝ := 6/9; let f : ℝ := 5/9
    let a : ℝ := 251/9; let b : ℝ := 249/9; let m : ℝ := 205/9; let H : ℝ := 41/59; let s0 : ℝ := 17/118; let s1 : ℝ := 1/26
    let F : ℝ := -9/2; let I : ℝ := -3/8; let G : ℝ := -318/5; let N : ℝ := 240/563; let t : ℝ := 1
    0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 0 ≤ s1 ∧
    k * F = 1 - J - c ∧ J * I = 1 - c - k ∧ G * (b * f - d * m) = b * (1 - i) - d * (a - 1) ∧ N * (i * b - d) = b * (1 - f) + d * (m - a) ∧
    m * G < a - 1 ∧ N + m < a ∧ f < 1 - i + d ∧ b * (J + c + k - 1) < c * (a - 1 + b - m) ∧ 0 < t ∧ t ≤ 1 ∧ t < b ∧
    1 - t + F * (t * (m / b)) < 0 ∧ I + t * (m / b - 1) < 0 ∧ 0 < H + t * (m / b - s0) ∧ 0 < (b - t) * N + t * a ∧
    1 - J ≤ k ∧ k ≤ 1 + J * (t * (m / b)) := by
  norm_num

/-- The inequalities of `BipyramidWithAViewTiltedFromARingEdgeIsLocallyRupert` can hold together. -/
example : let J : ℝ := 50/112; let c : ℝ := 95/112; let k : ℝ := 60/112; let i : ℝ := 38/112; let d : ℝ := 18/112; let f : ℝ := 75/112
    let a : ℝ := 204/112; let b : ℝ := 112/112; let m : ℝ := 79/112; let H : ℝ := 4451/4510; let s0 : ℝ := 63/2255; let s1 : ℝ := 105/4073
    let G : ℝ := 3316/3489; let N : ℝ := 947/1120; let z : ℝ := 1/16
    0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧ J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 0 < s1 ∧ b * s1 < m ∧
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) ∧ N * (i * b - d) = b * (1 - f) + d * (m - a) ∧
    m * G < a - 1 ∧ N + m < a ∧ f < 1 - i + d ∧ 0 < b * (1 - i) - d * (a - 1) ∧ 0 ≤ z ∧
    (m * G + 1 - a) / b + G * z ≤ 0 ∧ (N + m - a) / b + z ≤ 0 ∧ 0 ≤ 1 + (1 - J - c) / k * z ∧
    ((1 - i + d) * s0 + z * (1 - i)) * (m - b * s1) + z * d * s1 * (a - 1) < f * (s1 + z) * (a - 1) := by
  norm_num

end MinimalityExtra
