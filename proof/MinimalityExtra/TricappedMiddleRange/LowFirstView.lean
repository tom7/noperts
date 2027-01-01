module

public import MinimalityExtra.TricappedLevelViews
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# The first level view without a lower bound for the third coefficient

`TricappedLevelViews` treats the view `-l + u m + z w` for `z > b`. The same conclusion holds for `z ≤ b`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront
open Minimality.TricappedSweep

namespace Minimality.LevelCornerViews

variable {x : Fin 7 → ℝ³} {a b c d e f b31 b32 u z t : ℝ}

/-- **The first level view, below `b`.** As `isLocallyRupert_of_first_level_view`, but with `z ≤ b` in place of `z > b`, and with
`d₃ < b₃₁ z`. Then the solid is locally Rupert.

Why: After the same small change of the view the outline is the quadrilateral `0, 2, 1, 6`, and its heights have only one maximum,
at `2`. -/
theorem isLocallyRupert_of_first_level_view_low (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hu1 : u < 1) (hua : u < a) (hf : f ≤ 1)
    (level : ⟪x 1 - x 2, viewAt x u z⟫ = 0)
    (hzb : z ≤ b) (hp : f < b31 * z) (hze : 1 - u + u / e < z)
    (h06 : ⟪x 0, viewAt x u z⟫ < ⟪x 6, viewAt x u z⟫) (h62 : ⟪x 6, viewAt x u z⟫ < ⟪x 2, viewAt x u z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨d1, b1, b2⟩ := Minimality.NextToAHubEdge.numbers Fr.T c1
  obtain ⟨d2, b3, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  obtain ⟨d3, b5, -⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot c3
  have d0 : 0 < d := d1 ▸ Fr.T.ci.d0
  have e0 : 0 < e := d2 ▸ Fr.T.cj.d0
  have f0 : 0 < f := d3 ▸ Fr.T.ck.d0
  have u0 : 0 < u := by
    have : 0 < e / u := b3 ▸ Fr.T.cj.b0
    exact (div_pos_iff_of_pos_left e0).1 this
  have c0 : 0 < c := pos_of_mul_pos_left (b4 ▸ Fr.T.cj.b1 : 0 < c * e) e0.le
  have z0 : 0 < z := by have := div_pos u0 e0; linarith
  have ev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < b31 * (z - s) - f := near (g := fun s => b31 * (z - s) - f) (by fun_prop) (by simpa using hp)
  have ev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s - (1 - u + u / e) :=
    near (g := fun s => z - s - (1 - u + u / e)) (by fun_prop) (by simpa using hze)
  have ev4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < u - s ^ 2 := near (g := fun s => u - s ^ 2) (by fun_prop) (by simpa using u0)
  have ev5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < a - u + s ^ 2 := near (g := fun s => a - u + s ^ 2) (by fun_prop) (by simpa using hua)
  have ev7 := near_lt (continuous_height (x := x) (x 0) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
    (continuous_height (x := x) (x 6) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by simpa using h06)
  have ev8 := near_lt (continuous_height (x := x) (x 6) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
    (continuous_height (x := x) (x 1) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by
      have e1 : ⟪x 1, viewAt x u z⟫ = ⟪x 2, viewAt x u z⟫ := by
        rw [inner_sub_left] at level; linarith
      simpa [e1] using h62)
  have ev9 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < e * (z - s - (1 - u)) - u + s ^ 2 * (1 - e) :=
    near (g := fun s => e * (z - s - (1 - u)) - u + s ^ 2 * (1 - e)) (by fun_prop) (by
      have h1 : u / e < z - (1 - u) := by linarith
      rw [div_lt_iff₀ e0] at h1
      norm_num; linarith)
  have ev10 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s + (u - s ^ 2) - 1 :=
    near (g := fun s => z - s + (u - s ^ 2) - 1) (by fun_prop) (by
      have := div_pos u0 e0
      norm_num; linarith)
  obtain ⟨s, s2, s3, s4, s5, s7, s8, s9, s10, s0⟩ := (ev2.and (ev3.and (ev4.and (ev5.and (ev7.and
    (ev8.and (ev9.and (ev10.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))))))))).exists
  replace s0 : 0 < s := s0
  have s20 : 0 < s ^ 2 := pow_pos s0 2
  obtain ⟨t, ht⟩ : ∃ t, t = u + -1 * s ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = z - s := ⟨_, rfl⟩
  rw [← ht, ← hn] at s7 s8
  have t0 : 0 < t := by linarith
  have n0 : 0 < n := by linarith
  obtain ⟨cE, cF, cG⟩ := coords_viewAt Fr t n
  have H := faces_at (u := viewAt x t n) (y1 := 1) (y2 := -t) (y3 := -n) hS Fr cE cF cG
  have hf1 : 0 ≤ 1 - f := by linarith
  have m0 : 0 < n + t - 1 := by rw [ht, hn]; linarith
  have f123 : Front x {1, 2, 3} (viewAt x t n) := H.f123 (by linarith)
  have b016 : Back x {0, 1, 6} (viewAt x t n) := H.n016 (by
    rw [← d2, ← b4]
    have := mul_pos e0 n0
    have := mul_pos (mul_pos c0 e0) t0
    linarith)
  have f025 : Front x {0, 2, 5} (viewAt x t n) := H.p025 (by
    rw [← d1, ← b2]
    have := mul_pos d0 (show 0 < b - n by rw [hn]; linarith)
    linarith)
  have b024 : Back x {0, 2, 4} (viewAt x t n) := H.n024 (by
    rw [← d3, ← b5, hn]; linarith)
  have f035 : Front x {0, 3, 5} (viewAt x t n) := H.p035 (by
    rw [← d1, ← b1]
    have := mul_pos d0 (show 0 < a - t by linarith)
    linarith)
  have f036 : Front x {0, 3, 6} (viewAt x t n) := front036 hS Fr cE cF (by
    rw [← d2, ← b3]
    have e1 : e * 1 + e / u * -t = e / u * s ^ 2 := by rw [ht]; field_simp; ring
    rw [e1]; exact mul_pos (div_pos e0 u0) s20)
  have b124 : Back x {1, 2, 4} (viewAt x t n) := H.n124 (by
    rw [← d3]
    have := mul_nonneg hf1 n0.le
    have := mul_pos f0 (show 0 < 1 - t by linarith)
    linarith)
  have f136 : Front x {1, 3, 6} (viewAt x t n) := H.p136 (by
    rw [← d2]
    have e3 : -t - e * (1 + -t + -n) = e * (n - (1 - u)) - u + s ^ 2 * (1 - e) := by rw [ht]; ring
    rw [e3, hn]; exact s9)
  have f235 : Front x {2, 3, 5} (viewAt x t n) := H.p235 (by
    rw [← d1]
    have := mul_pos d0 m0
    linarith)
  refine unimodal (x := x) (k := 3) (by norm_num) (l := ![0, 2, 1, 6]) (by decide) (view_ne Fr cE) (fun i => ?_) 1 (fun i h1 h2 => ?_)
  · fin_cases i
    · exact edge f025 b024 0 2
    · exact edge f123 b124 2 1
    · exact edge f136 b016 1 6
    · exact edge f036 b016 6 0
  · fin_cases i
    · exact Or.inl s7
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact Or.inl s8

/-- **The first level view, four inequalities.** With the letters of `isLocallyRupert_of_first_level_view_of_products`: if `alpha > 0`,
`lambda > u / e`, `lambda Z > X`, `lambda (Z - 1) > X - P`, `lambda (Z - 1 - c e) > X - (1 + c e) P` and `d₃ < b₃₁ (1 - u + u / e)`,
then the solid is locally Rupert. No comparison of `lambda` with `b` is needed.

Why: In the view `lambda w - n` the corners `1` and `2` have the same height. The outline is a pentagon if `lambda + 1 - u > b`
and a quadrilateral otherwise. -/
theorem isLocallyRupert_of_first_level_view_of_four (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hu1 : u < 1) (hua : u < a) (hf : f ≤ 1) (b310 : 0 < b31) (hp : f < b31 * (1 - u + u / e))
    {l m w y n : ℝ³} {k Z X P C : ℝ} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0)
    (hy : y = w - m) (hn : n = l - u • m - (1 - u) • w) (k0 : 0 < k) (hk : ⟪w, y⟫ = k)
    (hZ : ⟪w, w⟫ = Z * k) (hX : ⟪w, n⟫ = X * k) (hP : ⟪y, n⟫ = P * k) (hC : ⟪n, n⟫ = C * k)
    (alpha0 : 0 < X + (1 - u))
    (R1 : u * (X + (1 - u)) < e * (C + (1 - u) * P))
    (R3 : (X + (1 - u)) * X < (C + (1 - u) * P) * Z)
    (R4 : (X + (1 - u)) * (X - P) < (C + (1 - u) * P) * (Z - 1))
    (R5 : (X + (1 - u)) * (X - (1 + c * e) * P) < (C + (1 - u) * P) * (Z - 1 - c * e)) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨-, b3, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  obtain ⟨d2, -, -⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  have e0 : 0 < e := d2 ▸ Fr.T.cj.d0
  have u0 : 0 < u := by
    have : 0 < e / u := b3 ▸ Fr.T.cj.b0
    exact (div_pos_iff_of_pos_left e0).1 this
  have c0 : 0 < c := pos_of_mul_pos_left (b4 ▸ Fr.T.cj.b1 : 0 < c * e) e0.le
  have E0 : 0 < 1 + e / u + c * e - e := by
    have h := Fr.T.cj.D0
    simp only [D] at h
    rw [← d2, ← b3, ← b4] at h; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = (C + (1 - u) * P) / (X + (1 - u)) := ⟨_, rfl⟩
  have hLa : L * (X + (1 - u)) = C + (1 - u) * P := by rw [hL]; field_simp
  have pos : ∀ {q : ℝ}, 0 < L * q * (X + (1 - u)) → 0 < L * q := fun h => pos_of_mul_pos_left h alpha0.le
  have L1 : u / e < L := by
    rw [hL, div_lt_div_iff₀ e0 alpha0]; linarith
  have gt : ∀ {g q : ℝ}, (X + (1 - u)) * g < (C + (1 - u) * P) * q → g < L * q := fun {g q} h => by
    refine lt_of_mul_lt_mul_left (a := X + (1 - u)) (h.trans_eq ?_) alpha0.le
    rw [← hLa]; ring
  have W := gt R3
  have M := gt R4
  have I := gt R5
  obtain ⟨V, hV⟩ : ∃ V, V = L • w - n := ⟨_, rfl⟩
  have Vview : viewAt x u (L + (1 - u)) = V := by
    rw [hV, hn, hl, hm, hw, viewAt]; module
  have Vw : ⟪w, V⟫ = (L * Z - X) * k := by
    rw [hV, inner_sub_right, real_inner_smul_right, hZ, hX]; ring
  have Vy : ⟪y, V⟫ = (L - P) * k := by
    rw [hV, inner_sub_right, real_inner_smul_right, real_inner_comm w y, hk, hP]; ring
  have lm : l - m = n + (1 - u) • y := by rw [hn, hy]; module
  have wlm : ⟪w, l - m⟫ = (X + (1 - u)) * k := by
    rw [lm, inner_add_right, real_inner_smul_right, hX, hk]; ring
  have level : ⟪l - m, V⟫ = 0 := by
    have nlm : ⟪n, l - m⟫ = (C + (1 - u) * P) * k := by
      rw [lm, inner_add_right, real_inner_smul_right, real_inner_comm y n, hC, hP]; ring
    rw [hV, inner_sub_right, real_inner_smul_right, real_inner_comm w (l - m), real_inner_comm n (l - m), wlm, nlm, ← hLa]
    ring
  have l12 : x 1 - x 2 = l - m := by rw [hl, hm]; module
  have d0x : ∀ i, ⟪x i, V⟫ = ⟪x i - x 0, V⟫ + ⟪x 0, V⟫ := fun i => by rw [inner_sub_left]; ring
  have m2 : ⟪x 2 - x 0, V⟫ = (L * Z - X) * k - (L - P) * k := by
    rw [← hm, show m = w - y by rw [hy]; module, inner_sub_left, Vw, Vy]
  have l1 : ⟪x 1 - x 0, V⟫ = ⟪x 2 - x 0, V⟫ := by
    rw [← hl, ← hm]; rw [inner_sub_left] at level; linarith
  have E6 : x 0 + (e / u) • x 1 + (c * e) • x 3 = e • x 2 + (1 + e / u + c * e - e) • x 6 := c2
  have k6 : (1 + e / u + c * e - e) * ⟪x 6 - x 0, V⟫
      = (e / u) * ⟪x 1 - x 0, V⟫ + (c * e) * ⟪x 3 - x 0, V⟫ - e * ⟪x 2 - x 0, V⟫ := by
    have h := congrArg (fun z => ⟪z, V⟫) E6
    simp only [inner_add_left, real_inner_smul_left] at h
    simp only [inner_sub_left]; linear_combination -h
  have w3 : ⟪x 3 - x 0, V⟫ = (L * Z - X) * k := by rw [← hw, Vw]
  have Wpos : 0 < (L * Z - X) * k := mul_pos (by linarith) k0
  have Mpos : 0 < (L * Z - X) * k - (L - P) * k := by
    rw [← sub_mul]; exact mul_pos (by linarith) k0
  have h06 : 0 < ⟪x 6 - x 0, V⟫ := by
    have ge : 0 < e / u - e := by
      have : e < e / u := by rw [lt_div_iff₀ u0]; exact mul_lt_of_lt_one_right e0 hu1
      linarith
    refine pos_of_mul_pos_right (a := 1 + e / u + c * e - e) ?_ E0.le
    rw [k6, l1, m2, w3]
    have := mul_pos ge Mpos
    have := mul_pos (mul_pos c0 e0) Wpos
    linarith
  have h62 : ⟪x 6 - x 0, V⟫ < ⟪x 2 - x 0, V⟫ := by
    refine lt_of_mul_lt_mul_left (a := 1 + e / u + c * e - e) ?_ E0.le
    rw [k6, l1, m2, w3]
    have : 0 < (L * (Z - 1 - c * e) - (X - (1 + c * e) * P)) * k := mul_pos (by linarith) k0
    linarith
  have i1 : ⟪l - m, viewAt x u (L + (1 - u))⟫ = 0 := by rw [Vview]; exact level
  have i2 : 0 < ⟪x 3 - x 0, x 1 - x 2⟫ := by rw [← hw, l12, wlm]; exact mul_pos alpha0 k0
  have i3 : ⟪x 0, viewAt x u (L + (1 - u))⟫ < ⟪x 6, viewAt x u (L + (1 - u))⟫ := by rw [Vview, d0x 6]; linarith
  have i4 : ⟪x 6, viewAt x u (L + (1 - u))⟫ < ⟪x 2, viewAt x u (L + (1 - u))⟫ := by rw [Vview, d0x 6, d0x 2]; linarith
  rw [← l12] at i1
  by_cases hb : L + (1 - u) ≤ b
  · refine isLocallyRupert_of_first_level_view_low (z := L + (1 - u)) hS c1 c2 c3 hu1 hua hf i1 hb ?_ (by linarith) i3 i4
    exact hp.trans (mul_lt_mul_of_pos_left (by linarith) b310)
  · exact isLocallyRupert_of_first_level_view (z := L + (1 - u)) hS c1 c2 c3 hu1 hua hf i1 i2 (not_le.1 hb) (by linarith) i3 i4

/-! ### An example

The caps have `(a, b, c, d, e, p, q, u, f) = (9/10, 4/5, 1/2, 1, 2, 3/10, 1/5, 4/5, 1)`, and `l`, `m`, `w` are such that
`Z = 74 / 25`, `X = P = 0`, `C = 9 / 100`, so `lambda = 9 / 20`. This is above `u / e = 2 / 5` and below `b - (1 - u) = 3 / 5`. -/

/-- The solid with the edges `l`, `m`, `w` at the hub. -/
noncomputable def lowSolid (l m w : ℝ³) : Fin 7 → ℝ³ :=
  ![0, l, m, w, (2 / 5 : ℝ) • l + (3 / 5 : ℝ) • m + (-3 / 25 : ℝ) • w, (-10 / 17 : ℝ) • l + (9 / 17 : ℝ) • m + (8 / 17 : ℝ) • w,
    (1 : ℝ) • l + (-4 / 5 : ℝ) • m + (2 / 5 : ℝ) • w]

theorem lowSolid_solid {l m w E F G : ℝ³} (El : ⟪E, l⟫ = 1) (Em : ⟪E, m⟫ = 0) (Ew : ⟪E, w⟫ = 0) (Fl : ⟪F, l⟫ = 0)
    (Fm : ⟪F, m⟫ = 1) (Fw : ⟪F, w⟫ = 0) (Gl : ⟪G, l⟫ = 0) (Gm : ⟪G, m⟫ = 0) (Gw : ⟪G, w⟫ = 1) : Solid (lowSolid l m w) := by
  have key : ∀ (t : Finset (Fin 7)) (α β γ : ℝ),
      (∀ i ∈ t, ∀ j, (j ∈ t → (![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -10 / 17 * α + 9 / 17 * β + 8 / 17 * γ,
          1 * α + -4 / 5 * β + 2 / 5 * γ] : Fin 7 → ℝ) j
          = ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -10 / 17 * α + 9 / 17 * β + 8 / 17 * γ,
            1 * α + -4 / 5 * β + 2 / 5 * γ] i) ∧
        (j ∉ t → (![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -10 / 17 * α + 9 / 17 * β + 8 / 17 * γ,
          1 * α + -4 / 5 * β + 2 / 5 * γ] : Fin 7 → ℝ) j
          < ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -10 / 17 * α + 9 / 17 * β + 8 / 17 * γ,
            1 * α + -4 / 5 * β + 2 / 5 * γ] i)) → ∃ n, IsOuterNormal (lowSolid l m w) t n := by
    intro t α β γ h
    refine ⟨α • E + β • F + γ • G, fun i hi j => ?_⟩
    have v : ∀ i, ⟪α • E + β • F + γ • G, lowSolid l m w i⟫ = ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ,
        -10 / 17 * α + 9 / 17 * β + 8 / 17 * γ, 1 * α + -4 / 5 * β + 2 / 5 * γ] i := fun i => by
      fin_cases i <;> simp [lowSolid, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        El, Em, Ew, Fl, Fm, Fw, Gl, Gm, Gw]
    rw [v i, v j]; exact h i hi j
  intro t ht
  simp only [Minimality.TricappedViews.faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine key _ 0 (-1 / 5) (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 0 (-1 / 2) (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-3 / 10) 0 (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-4 / 5) 0 (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-9 / 10) (-1) 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-4 / 5) (-1) 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 1 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 1 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 (1 / 2) 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 0 1 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num

theorem lowSolid_caps (l m w : ℝ³) :
    IsCapWithNumbers (lowSolid l m w) 1 2 3 5 1 (9 / 10 * 1) (4 / 5 * 1) ∧
    IsCapWithNumbers (lowSolid l m w) 2 1 3 6 2 (2 / (4 / 5)) (1 / 2 * 2) ∧
    IsCapWithNumbers (lowSolid l m w) 3 1 2 4 1 (10 / 3) 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsCapWithNumbers, lowSolid] <;> module

/-- Here the outline of the view is a quadrilateral. -/
example : IsLocallyRupert (univ.image (lowSolid !₂[1 / 5, 7 / 5, 3 / 10] !₂[0, 7 / 5, 0] !₂[1, 7 / 5, 0])) := by
  obtain ⟨c1, c2, c3⟩ := lowSolid_caps !₂[1 / 5, 7 / 5, 3 / 10] !₂[0, 7 / 5, 0] !₂[1, 7 / 5, 0]
  refine isLocallyRupert_of_first_level_view_of_four (l := !₂[1 / 5, 7 / 5, 3 / 10]) (m := !₂[0, 7 / 5, 0]) (w := !₂[1, 7 / 5, 0])
    (y := !₂[1, 0, 0]) (n := !₂[0, 0, 3 / 10]) (k := 1) (Z := 74 / 25) (X := 0) (P := 0) (C := 9 / 100)
    (lowSolid_solid (E := !₂[0, 0, 10 / 3]) (F := !₂[-1, 5 / 7, -8 / 3]) (G := !₂[1, 0, -2 / 3])
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) c1 c2 c3 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by simp [lowSolid]) (by simp [lowSolid]) (by simp [lowSolid]) ?_ ?_ one_pos ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals first
    | (ext i; fin_cases i <;> simp <;> norm_num)
    | norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]


end Minimality.LevelCornerViews
