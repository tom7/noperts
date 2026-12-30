module

public import Mathlib.Tactic

/-!
# The middle range of the tricapped tetrahedron as a statement about real numbers

In the middle range neither of the two level views settles every shape directly. This file reduces what is left to the
question whether a small system of inequalities (`Sys`) in three unknowns `W`, `R`, `L` has a solution, for six numbers
`b`, `c`, `h`, `t`, `alpha`, `M` in a box (`Box`). Nothing here uses geometry.

* `NoSolution`: the statement that the system never has a solution.
* `reduce`: from the comparisons of a solid and the failure of the two views one obtains a solution.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange

/-- `Z - 1`, in terms of the six numbers. -/
noncomputable def Tm (c h t M : ℝ) : ℝ := (M + c * (1 - h)) / t

/-- The largest value of `1 / d₁` that the comparison of the two caps allows, but at most `1`. -/
noncomputable def vbar (b c h t alpha M : ℝ) : ℝ :=
  min 1 (((t + (h + c * (1 - h))) * (b - alpha) - (b - h) * (alpha - M)) / ((t + (h + c * (1 - h))) * Tm c h t M + (alpha - M)))

noncomputable def Kbar (b c h t alpha M : ℝ) : ℝ := (b - vbar b c h t alpha M * Tm c h t M) / alpha

/-- The least value of `R` that the comparison of the corner `3` with the cap `6` allows. -/
noncomputable def lower (b c h t alpha M W : ℝ) : ℝ :=
  t * alpha + ((b + c - b * c) * (t * Tm c h t M - W) - c * t * b + b * c * (alpha - h - W)) / c

/-- The bound for `R` from the failure of the last inequality of the first view. -/
noncomputable def upper (c h t alpha M W : ℝ) : ℝ :=
  alpha * t * ((1 + c * (1 - h) / t) * W - c * (1 - h) / t * (alpha - h)) / M

/-- The six numbers. The last three fields follow from the others for the numbers that come from a solid. -/
structure Box (b c h t alpha M : ℝ) : Prop where
  h0 : 0 < h
  hb : h < b
  b1 : b < 1
  c0 : 0 < c
  c1 : c < 1
  t0 : h * (1 - h) < t
  t1 : t ≤ 1 - h
  M0 : 0 < M
  MX : M < alpha - h
  ab : alpha < b
  v0 : 0 < vbar b c h t alpha M
  K1 : 1 < Kbar b c h t alpha M
  VK : Kbar b c h t alpha M * h < b + vbar b c h t alpha M

/-- The box is not empty. -/
example : Box (9 / 10) (1 / 2) (1 / 10) (1 / 2) (3 / 10) (1 / 20) := by
  have v : vbar (9 / 10) (1 / 2) (1 / 10) (1 / 2) (3 / 10) (1 / 20) = 43 / 130 := by
    rw [vbar, Tm, min_eq_right (by norm_num)]; norm_num
  have K : Kbar (9 / 10) (1 / 2) (1 / 10) (1 / 2) (3 / 10) (1 / 20) = 74 / 39 := by rw [Kbar, v, Tm]; norm_num
  constructor <;> norm_num [v, K]

/-- The system in the three unknowns `W`, `R`, `L`. -/
structure Sys (b c h t alpha M W R L : ℝ) : Prop where
  MW : M < W
  WX : W ≤ alpha - h
  Wb : W < (b - h) * Tm c h t M
  We : W < (t / (1 - h) - h) * Tm c h t M
  low : lower b c h t alpha M W ≤ R
  up : R ≤ max (t * alpha) (upper c h t alpha M W)
  tight : R = lower b c h t alpha M W ∨ R = t * alpha ∨ R = upper c h t alpha M W
  L0 : 0 ≤ L
  l16 : (1 - c) * ((b - h) * alpha - R - h * W) + c * (b - alpha) ≤ (c + (1 - c) * h) * L
  lB : Kbar b c h t alpha M * (R + h * alpha) - b * alpha ≤ (b + vbar b c h t alpha M - Kbar b c h t alpha M * h) * L
  e19 : vbar b c h t alpha M < c →
    (h + c * (1 - h) - vbar b c h t alpha M) * ((1 - h) * (W + L) - h * (alpha - W))
      ≤ h * (1 - c) * (vbar b c h t alpha M * (Tm c h t M + alpha) + W + R)
  q : (W + (h + c * (1 - h)) * Tm c h t M) * L
      < c * Tm c h t M * R - c * alpha * W + c * h * max 0 (W - Tm c h t M * (alpha - h - W))

/-- **The statement that is left.** -/
def NoSolution : Prop := ∀ b c h t alpha M : ℝ, Box b c h t alpha M → ∀ W R L : ℝ, ¬ Sys b c h t alpha M W R L

/-- Move down along the line `R + i W = constant` until a lower or an upper bound for `R` is tight. -/
theorem slide {h0 s k0 k1 i W R : ℝ} (hs : i < s) (hi : 0 ≤ i) (hk : 0 ≤ k1) (lo : h0 - s * W ≤ R) (up : R ≤ k0 + k1 * W) :
    ∃ W' R', W' ≤ W ∧ R' + i * W' = R + i * W ∧ h0 - s * W' ≤ R' ∧ R' ≤ k0 + k1 * W' ∧ (R' = h0 - s * W' ∨ R' = k0 + k1 * W') := by
  have si : 0 < s - i := sub_pos.2 hs
  obtain ⟨D, hD⟩ : ∃ D, D = (R - (h0 - s * W)) / (s - i) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ div_nonneg (by linarith) si.le
  have eD : D * (s - i) = R - (h0 - s * W) := by rw [hD]; field_simp
  by_cases first : (k1 + i) * D ≤ k0 + k1 * W - R
  · refine ⟨W - D, R + i * D, by linarith, by ring, ?_, ?_, Or.inl ?_⟩
    · exact le_of_eq (by linear_combination eD)
    · linarith
    · linear_combination -eD
  · have first' := not_le.1 first
    have ki : 0 < k1 + i := by
      rcases (add_nonneg hk hi).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at first'; linarith
    obtain ⟨E, hE⟩ : ∃ E, E = (k0 + k1 * W - R) / (k1 + i) := ⟨_, rfl⟩
    have E0 : 0 ≤ E := hE ▸ div_nonneg (by linarith) ki.le
    have eE : E * (k1 + i) = k0 + k1 * W - R := by rw [hE]; field_simp
    have ED : E ≤ D := le_of_mul_le_mul_right (by linarith) ki
    refine ⟨W - E, R + i * E, by linarith, by ring, ?_, ?_, Or.inr ?_⟩
    · have := mul_le_mul_of_nonneg_right ED si.le
      linarith
    · exact le_of_eq (by linear_combination eE)
    · linear_combination eE

/-- **The reduction.** The letters are those of a solid: `i = 1 - a`, `h = 1 - u`, `t = u / d₂`, `v = 1 / d₁`, `T = Z - 1`,
`M = t (Z - 1 - c d₂)`, `alpha = X + h`, `W = X - P`, `R = C + h P`, `U = P + (a - u) Y`. The hypotheses `S`, …, `h19` are
comparisons of heights, `failA` and `failB` say that the inequalities of the two level views do not all hold.

Why: First `M < W`, since otherwise the first view works. Then the failure of the second view gives a bound for
`N = R + h U - i P`, the largest possible `v` can be used, `W` can be lowered with `R + i W` fixed, and `i` is replaced by `0` or `h`. -/
theorem reduce {b c h t alpha M i v p q T W R U : ℝ}
    (c0 : 0 < c) (c1 : c < 1) (h0 : 0 < h) (hb : h < b) (b1 : b < 1) (i0 : 0 ≤ i) (ih : i < h)
    (t0 : h * (1 - h) < t) (t1 : t ≤ 1 - h) (v0 : 0 < v) (v1 : v ≤ 1) (M0 : 0 < M) (hT : t * T = M + c * (1 - h)) (al : 0 < alpha)
    (S : (b - i + v) * (alpha - M) ≤ (t + (h + c * (1 - h))) * (b - alpha - v * T))
    (h13 : (b + c - b * c) * (t * T - W) - c * t * b + b * c * (alpha - h - W) ≤ c * (R - t * alpha))
    (P0 : W ≤ alpha - h)
    (h16 : 0 ≤ (1 - c) * ((R + h * U - i * (alpha - h - W)) - (b - i) * alpha) + c * (U - (b - i)))
    (h46 : (p + q) * (U - (alpha - i)) ≤ q * ((R + h * U - i * (alpha - h - W)) - p * (alpha - i)))
    (hp : h ≤ p) (pb : p < b) (pe : p * (1 - h) < t) (q0 : 0 < q) (qc : q < c)
    (h25 : W ≤ (p - h) * T)
    (h19 : v < c → (h + c * (1 - h) - v) * ((1 - h) * (W + (U - (alpha - i))) - (h - i) * (alpha - W))
      ≤ (h - i) * (1 - c) * (v * (T + alpha) + W + R))
    (failA : ¬ (t * alpha < R ∧ alpha * (alpha - h) < R * (T + 1) ∧ alpha * W < R * T ∧
      alpha * ((alpha - h) - (1 + c * (1 - h) / t) * (alpha - h - W)) < R * (T - c * (1 - h) / t)))
    (failB : ¬ ((b - i) * alpha < R + h * U - i * (alpha - h - W) ∧
      alpha * ((b + v) * U - v * (alpha - i)) < (b - v * T) * (R + h * U - i * (alpha - h - W)))) :
    Box b c h t alpha M ∧ ∃ W' R' L, Sys b c h t alpha M W' R' L := by
  have u0 : 0 < 1 - h := by linarith
  have tp : 0 < t := lt_trans (mul_pos h0 u0) t0
  have T0 : 0 < T := by
    have : 0 < t * T := by rw [hT]; have := mul_pos c0 u0; linarith
    exact pos_of_mul_pos_right this tp.le
  have eT : Tm c h t M = T := by rw [Tm, ← hT]; field_simp
  have eI : T - c * (1 - h) / t = M / t := by
    field_simp; linear_combination hT
  have ce0 : 0 ≤ c * (1 - h) / t := (div_pos (mul_pos c0 u0) tp).le
  have Mt0 : 0 < M / t := div_pos M0 tp
  have MtT : M / t ≤ T := by linarith
  have j0 : 0 < b + c - b * c := by
    have := mul_pos (show 0 < 1 - b by linarith) c0
    linarith
  have ju : 0 < (b + c - b * c) * (1 - h) - t * b := by
    have := mul_pos (mul_pos c0 (show 0 < 1 - b by linarith)) u0
    have := mul_le_mul_of_nonneg_right t1 (show 0 ≤ b by linarith)
    linarith
  -- the first view works unless `M < W`
  have MW : M < W := by
    by_contra hW
    have hW : W ≤ M := not_lt.1 hW
    apply failA
    obtain ⟨P, eP⟩ : ∃ P, P = alpha - h - W := ⟨_, rfl⟩
    have P00 : 0 ≤ P := by linarith
    have key : b * P + ((b + c - b * c) * (1 - h) - t * b) ≤ R - t * alpha := by
      refine le_of_mul_le_mul_left ?_ c0
      have := mul_le_mul_of_nonneg_left (show c * (1 - h) ≤ t * T - W by linarith) j0.le
      rw [eP]; linarith
    have bP : 0 ≤ b * P := mul_nonneg (by linarith) P00
    have Rt : t * alpha < R := by linarith
    have R0 : 0 < R := lt_trans (mul_pos tp al) Rt
    have IP : 0 ≤ (1 + c * (1 - h) / t) * P := mul_nonneg (by linarith) P00
    rw [eI, ← eP]
    have main : alpha * (alpha - h - (1 + c * (1 - h) / t) * P) < R * (M / t) ∧ alpha * W < R * (M / t) ∧
        alpha * (alpha - h) < R * (M / t) + R := by
      by_cases hd : alpha ≤ M
      · have k1 : alpha * M < R * (M / t) := by
          have := mul_lt_mul_of_pos_right Rt Mt0
          rwa [show t * alpha * (M / t) = alpha * M by field_simp] at this
        have k2 : alpha * (alpha - h) < alpha * M := mul_lt_mul_of_pos_left (by linarith) al
        have k3 := mul_le_mul_of_nonneg_left P0 al.le
        have k4 := mul_nonneg al.le IP
        exact ⟨by linarith, by linarith, by linarith⟩
      · have ab : alpha < b := by
          have h1 : 0 < (b - i + v) * (alpha - M) := mul_pos (by linarith) (by linarith [not_le.1 hd])
          have h2 : 0 < b - alpha - v * T := by
            refine pos_of_mul_pos_right (lt_of_lt_of_le h1 S) ?_
            have := mul_pos c0 u0; linarith
          have := mul_pos v0 T0
          linarith
        have Rp : alpha * (t + P) < R := by
          have := mul_le_mul_of_nonneg_right ab.le P00
          linarith
        have k1 : alpha * (t + P) * (M / t) < R * (M / t) := mul_lt_mul_of_pos_right Rp Mt0
        have k0 : alpha * (t + P) * (M / t) = alpha * M + alpha * P * (M / t) := by field_simp
        have k2 : 0 ≤ alpha * P * (M / t) := mul_nonneg (mul_nonneg al.le P00) Mt0.le
        have k3 := mul_le_mul_of_nonneg_left hW al.le
        have k4 := mul_nonneg al.le IP
        have k5 : alpha * P ≤ R := by have := mul_pos al tp; linarith
        have eX : alpha * (alpha - h) = alpha * W + alpha * P := by rw [eP]; ring
        have k6 : alpha * (alpha - h - (1 + c * (1 - h) / t) * P) ≤ alpha * W :=
          mul_le_mul_of_nonneg_left (by have := mul_nonneg ce0 P00; linarith) al.le
        have k7 : alpha * W < R * (M / t) := by linarith
        refine ⟨by linarith, k7, ?_⟩
        have : alpha * P < R := by have := mul_pos al tp; linarith
        linarith
    obtain ⟨m1, m2, m3⟩ := main
    have n1 := mul_le_mul_of_nonneg_left MtT R0.le
    exact ⟨Rt, by linarith, by linarith, m1⟩
  have MX : M < alpha - h := MW.trans_le P0
  have ab : alpha < b ∧ alpha < b - v * T := by
    have h1 : 0 < (b - i + v) * (alpha - M) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < b - alpha - v * T := by
      refine pos_of_mul_pos_right (lt_of_lt_of_le h1 S) ?_
      have := mul_pos c0 u0; linarith
    have := mul_pos v0 T0
    exact ⟨by linarith, by linarith⟩
  -- the bound from the first view
  have upR : R ≤ t * alpha ∨ R ≤ upper c h t alpha M W := by
    by_cases Rt : R ≤ t * alpha
    · exact Or.inl Rt
    right
    have Rt := not_le.1 Rt
    have R0 : 0 < R := lt_trans (mul_pos tp al) Rt
    have pt : p - h < t := by
      have := mul_le_mul_of_nonneg_right (show p ≤ 1 by linarith) h0.le
      linarith
    have WtT : W < t * T := h25.trans_lt (mul_lt_mul_of_pos_right pt T0)
    have c3 : alpha * W < R * T := by
      have k1 := mul_lt_mul_of_pos_left WtT al
      have k2 := mul_lt_mul_of_pos_right Rt T0
      linarith
    have PR : alpha * (alpha - h - W) < R := by
      by_contra hc
      have hc := not_lt.1 hc
      have Pt : t < alpha - h - W := by
        refine lt_of_mul_lt_mul_left (a := alpha) ?_ al.le
        linarith
      have k1 : b * (alpha - h - W - t) ≤ R - t * alpha := by
        refine le_of_mul_le_mul_left ?_ c0
        have := mul_nonneg j0.le (sub_nonneg.2 WtT.le)
        linarith
      have k2 := mul_lt_mul_of_pos_right ab.1 (sub_pos.2 Pt)
      linarith
    have c2 : alpha * (alpha - h) < R * (T + 1) := by linarith
    have c4 : R * (M / t) ≤ alpha * ((alpha - h) - (1 + c * (1 - h) / t) * (alpha - h - W)) := by
      by_contra hc
      exact failA ⟨Rt, c2, c3, by rw [eI]; exact not_le.1 hc⟩
    rw [upper, le_div_iff₀ M0]
    have := mul_le_mul_of_nonneg_left c4 tp.le
    rw [show t * (R * (M / t)) = R * M by field_simp] at this
    refine this.trans_eq ?_
    ring
  -- the second view
  obtain ⟨x, hx⟩ : ∃ x, x = alpha - i := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = U - x := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = R + h * U - i * (alpha - h - W) := ⟨_, rfl⟩
  have eU : U = x + L := by rw [hL]; ring
  rw [← hN] at h16 h46 failB
  rw [← hx] at h46 failB h19
  rw [← hL] at h46 h19
  have x0 : 0 < x := by linarith
  have s0 : 0 < b - i := by linarith
  have bvT : 0 < b - v * T := al.trans ab.2
  have B1 : (b - v * T) * N ≤ alpha * ((b + v) * U - v * x) := by
    by_cases hNs : N ≤ (b - i) * alpha
    · have Us : b - i ≤ U := by
        refine le_of_mul_le_mul_left ?_ c0
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 c1.le) (sub_nonpos.2 hNs)
        linarith
      have k1 := mul_le_mul_of_nonneg_left hNs bvT.le
      have k2 : (b - v * T) * ((b - i) * alpha) ≤ alpha * ((b + v) * U - v * x) := by
        have m1 := mul_le_mul_of_nonneg_left Us (show 0 ≤ alpha * (b + v) by exact mul_nonneg al.le (by linarith))
        have m2 := mul_le_mul_of_nonneg_left (show x ≤ b - i by linarith [ab.1]) (mul_nonneg al.le v0.le)
        have m3 := mul_nonneg (mul_nonneg al.le s0.le) (mul_nonneg v0.le T0.le)
        linarith
      exact k1.trans k2
    · exact not_lt.1 fun h => failB ⟨not_le.1 hNs, h⟩
  have L0 : 0 < L := by
    by_contra hc
    have hc := not_lt.1 hc
    have Ux : U ≤ x := by linarith
    have Us : U < b - i := by linarith [ab.1]
    have Ns : (b - i) * alpha < N := by
      have h1 : 0 < (1 - c) * (N - (b - i) * alpha) := by
        have := mul_pos c0 (sub_pos.2 Us)
        linarith
      exact sub_pos.1 (pos_of_mul_pos_right h1 (by linarith))
    have N0 : 0 < N := lt_trans (mul_pos s0 al) Ns
    have k1 := mul_lt_mul_of_pos_right ab.2 N0
    have k2 := mul_lt_mul_of_pos_left Ns al
    have k3 : b * x ≤ (b - i) * alpha := by
      have := mul_nonneg i0 (sub_nonneg.2 ab.1.le)
      rw [hx]; linarith
    have k4 := mul_le_mul_of_nonneg_left k3 al.le
    have k5 : alpha * ((b + v) * U - v * x) ≤ alpha * (b * x) := by
      refine mul_le_mul_of_nonneg_left ?_ al.le
      have := mul_le_mul_of_nonneg_left Ux (show 0 ≤ b + v by linarith)
      linarith
    linarith
  have four : (p + c) * L < c * (N - p * x) := by
    have p0 : 0 < p := h0.trans_le hp
    have h1 : p * L ≤ q * (N - p * x - L) := by linarith
    have h2 : 0 < N - p * x - L := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos p0 L0) h1) q0.le
    have := mul_lt_mul_of_pos_right qc h2
    linarith
  have N0 : 0 < N := by
    have p0 : 0 < p := h0.trans_le hp
    have h1 : 0 < c * (N - p * x) := lt_trans (mul_pos (by linarith) L0) four
    have := pos_of_mul_pos_right h1 c0.le
    have := mul_pos p0 x0
    linarith
  -- the largest `v`
  obtain ⟨V, hV⟩ : ∃ V, V = vbar b c h t alpha M := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = t + (h + c * (1 - h)) := ⟨_, rfl⟩
  have A0 : 0 < A := by have := mul_pos c0 u0; linarith
  have d0 : 0 < alpha - M := by linarith
  have den : 0 < A * T + (alpha - M) := add_pos (mul_pos A0 T0) d0
  have eV : V = min 1 ((A * (b - alpha) - (b - h) * (alpha - M)) / (A * T + (alpha - M))) := by rw [hV, vbar, eT, hA]
  have vV : v ≤ V := by
    rw [eV]; refine le_min v1 ?_
    rw [le_div_iff₀ den]
    have := mul_le_mul_of_nonneg_right (show b - h ≤ b - i by linarith) d0.le
    rw [← hA] at S
    linarith
  have V1 : V ≤ 1 := eV ▸ min_le_left _ _
  have V0 : 0 < V := v0.trans_le vV
  have bVT : alpha < b - V * T := by
    have h1 : V * (A * T + (alpha - M)) ≤ A * (b - alpha) - (b - h) * (alpha - M) := by
      rw [← le_div_iff₀ den, eV]; exact min_le_right _ _
    have h2 : 0 < (b - h + V) * (alpha - M) := mul_pos (by linarith) d0
    have h3 : 0 < A * (b - V * T - alpha) := by linarith
    linarith [pos_of_mul_pos_right h3 A0.le]
  obtain ⟨K, hK⟩ : ∃ K, K = Kbar b c h t alpha M := ⟨_, rfl⟩
  have eK : K * alpha = b - V * T := by rw [hK, Kbar, ← hV, eT]; field_simp
  have K1 : 1 < K := lt_of_mul_lt_mul_right (by linarith : (1 : ℝ) * alpha < K * alpha) al.le
  have three : K * N ≤ b * x + (b + V) * L := by
    refine le_of_mul_le_mul_left ?_ al
    have k1 : (b - V * T) * N ≤ (b - v * T) * N :=
      mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_right vV T0.le; linarith) N0.le
    have k2 : alpha * ((b + v) * U - v * x) ≤ alpha * (b * x + (b + V) * L) := by
      refine mul_le_mul_of_nonneg_left ?_ al.le
      have := mul_le_mul_of_nonneg_right vV L0.le
      rw [eU]; linarith
    rw [← mul_assoc, mul_comm alpha K, eK]
    exact k1.trans (B1.trans k2)
  have VK : K * h < b + V := by
    by_contra hc
    have hc := not_lt.1 hc
    have K0 : 0 < K := by linarith
    have k1 : (1 + p / c) * L + p * x < N := by
      have e : (1 + p / c) * L = (p + c) * L / c := by field_simp; ring
      have : (p + c) * L / c < N - p * x := by rw [div_lt_iff₀ c0]; linarith
      linarith
    have k2 := mul_lt_mul_of_pos_left k1 K0
    have Kp : K * h ≤ K * p := mul_le_mul_of_nonneg_left hp K0.le
    have k3 : b * x ≤ K * p * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
    have k4 : h ≤ 1 + p / c := by
      have : 0 ≤ p / c := div_nonneg (h0.le.trans hp) c0.le
      linarith
    have k5 := mul_le_mul_of_nonneg_left k4 K0.le
    have k6 : (b + V) * L ≤ K * (1 + p / c) * L := mul_le_mul_of_nonneg_right (hc.trans k5) L0.le
    linarith
  -- the two inequalities that change with `W`
  have eN : N = R + h * alpha + h * L - i * alpha + i * W := by rw [hN, eU, hx]; ring
  have e10 : (W + (h + c * (1 - h)) * T) * L < c * T * (R + i * W - i * (alpha - h)) - c * x * W := by
    have pT : h * T + W ≤ p * T := by linarith
    have k1 := mul_le_mul_of_nonneg_right pT L0.le
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pT x0.le) c0.le
    have k3 := mul_lt_mul_of_pos_right four T0
    have e : c * T * (R + i * W - i * (alpha - h)) - c * x * W = c * (N * T - (h * T + W) * x) - c * h * T * L := by
      rw [eN, hx]; ring
    linarith
  have e11 : V < c → (h + c * (1 - h) - V) * ((1 - h) * (W + L) - (h - i) * (alpha - W))
      ≤ (h - i) * (1 - c) * (V * (T + alpha) + W + R) := by
    intro Vc
    have vc : v < c := vV.trans_lt Vc
    obtain ⟨E, hE⟩ : ∃ E, E = (1 - h) * (W + L) - (h - i) * (alpha - W) := ⟨_, rfl⟩
    have id : ∀ z : ℝ, (h - i) * (1 - c) * (z * (T + alpha) + W + R) - (h + c * (1 - h) - z) * E
        = (h - i) * (1 - c) * (z * (T + alpha) + N - L) - (c - z + i * (1 - c)) * E := fun z => by
      rw [eN, hE]; ring
    have six : (c - v + i * (1 - c)) * E ≤ (h - i) * (1 - c) * (v * (T + alpha) + N - L) := by
      have := h19 vc
      rw [← hE] at this
      have := id v
      linarith
    have NL : 0 ≤ N - L := by
      have p0 : 0 < p := h0.trans_le hp
      have h1 : 0 < c * (N - p * x - L) := by
        have := mul_pos p0 L0
        linarith
      have := pos_of_mul_pos_right h1 c0.le
      have := mul_pos p0 x0
      linarith
    have ic : 0 ≤ i * (1 - c) := mul_nonneg i0 (by linarith)
    have kc : 0 ≤ (h - i) * (1 - c) := mul_nonneg (by linarith) (by linarith)
    have at' : (c - V + i * (1 - c)) * E ≤ (h - i) * (1 - c) * (V * (T + alpha) + N - L) := by
      by_cases E0 : 0 ≤ E
      · have m1 := mul_le_mul_of_nonneg_right (show c - V + i * (1 - c) ≤ c - v + i * (1 - c) by linarith) E0
        have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vV (show 0 ≤ T + alpha by linarith)) kc
        linarith
      · have m1 : (c - V + i * (1 - c)) * E ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_le.1 E0).le
        have m2 : 0 ≤ (h - i) * (1 - c) * (V * (T + alpha) + N - L) := by
          refine mul_nonneg kc ?_
          have := mul_nonneg V0.le (show 0 ≤ T + alpha by linarith)
          linarith
        linarith
    have := id V
    rw [← hE]; linarith
  -- lower `W`
  have slope : i < (b + c) / c := by
    rw [lt_div_iff₀ c0]
    have := mul_le_mul_of_nonneg_right (show i ≤ 1 by linarith) c0.le
    linarith
  have elow : ∀ z : ℝ, lower b c h t alpha M z
      = t * alpha + ((b + c - b * c) * (t * T) - c * t * b + b * c * (alpha - h)) / c - (b + c) / c * z := fun z => by
    rw [lower, eT]; field_simp; ring
  have low : lower b c h t alpha M W ≤ R := by
    rw [lower, eT, ← le_sub_iff_add_le', div_le_iff₀ c0]; linarith
  have move : ∃ W' R', W' ≤ W ∧ R' + i * W' = R + i * W ∧ lower b c h t alpha M W' ≤ R' ∧
      ((R' ≤ t * alpha ∧ (R' = lower b c h t alpha M W' ∨ R' = t * alpha)) ∨
        (R' ≤ upper c h t alpha M W' ∧ (R' = lower b c h t alpha M W' ∨ R' = upper c h t alpha M W'))) := by
    rcases upR with h1 | h1
    · obtain ⟨W', R', w, g, l, u, e⟩ := slide (k0 := t * alpha) (k1 := 0) slope i0 le_rfl (elow W ▸ low) (by linarith)
      rw [← elow] at l e
      rw [zero_mul, add_zero] at u e
      exact ⟨W', R', w, g, l, Or.inl ⟨u, e⟩⟩
    · have eup : ∀ z : ℝ, upper c h t alpha M z
          = -(alpha * t * (c * (1 - h) / t * (alpha - h)) / M) + alpha * t * (1 + c * (1 - h) / t) / M * z := fun z => by
        rw [upper]; ring
      have k1 : 0 ≤ alpha * t * (1 + c * (1 - h) / t) / M :=
        div_nonneg (mul_nonneg (mul_nonneg al.le tp.le) (by linarith)) M0.le
      obtain ⟨W', R', w, g, l, u, e⟩ := slide slope i0 k1 (elow W ▸ low) (eup W ▸ h1)
      rw [← elow] at l e
      rw [← eup] at u e
      exact ⟨W', R', w, g, l, Or.inr ⟨u, e⟩⟩
  obtain ⟨W', R', wW, G, low', br⟩ := move
  -- the point after the move is still to the right of `M`
  have MW' : M < W' := by
    by_contra hc
    have hc := not_lt.1 hc
    have sl : 0 ≤ (b + c) / c := div_nonneg (by linarith) c0.le
    have atM : t * alpha < lower b c h t alpha M M := by
      rw [lower, eT, show t * T - M = c * (1 - h) by linarith]
      refine lt_add_of_pos_right _ (div_pos ?_ c0)
      have m1 := mul_pos c0 ju
      have m2 := mul_nonneg (mul_nonneg (show 0 ≤ b by linarith) c0.le) (show 0 ≤ alpha - h - M by linarith)
      linarith
    have mono : lower b c h t alpha M M ≤ lower b c h t alpha M W' := by
      rw [elow M, elow W']
      have := mul_le_mul_of_nonneg_left hc sl
      linarith
    have le_up : R' ≤ t * alpha := by
      rcases br with ⟨u, -⟩ | ⟨u, -⟩
      · exact u
      · refine u.trans ?_
        rw [upper, div_le_iff₀ M0, show t * alpha * M = alpha * t * M by ring]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg al.le tp.le)
        have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + c * (1 - h) / t by linarith)
        have := mul_le_mul_of_nonneg_left MX.le ce0
        linarith
    linarith
  have W0 : 0 < W' := M0.trans MW'
  have eN' : N = R' + h * alpha + h * L - i * alpha + i * W' := by rw [eN]; linear_combination -G
  refine ⟨⟨h0, hb, b1, c0, c1, t0, t1, M0, MX, ab.1, hV ▸ V0, hK ▸ K1, hK ▸ hV ▸ VK⟩, W', R', L, ?_⟩
  have WT : W ≤ (b - h) * T := h25.trans (mul_le_mul_of_nonneg_right (by linarith) T0.le)
  refine ⟨MW', wW.trans P0, ?_, ?_, low', ?_, ?_, L0.le, ?_, ?_, ?_, ?_⟩
  · rw [eT]
    exact wW.trans_lt (h25.trans_lt (mul_lt_mul_of_pos_right (by linarith) T0))
  · rw [eT]
    refine wW.trans_lt (h25.trans_lt (mul_lt_mul_of_pos_right ?_ T0))
    have : p < t / (1 - h) := by rw [lt_div_iff₀ u0]; exact pe
    linarith
  · rcases br with ⟨u, -⟩ | ⟨u, -⟩
    · exact le_max_of_le_left u
    · exact le_max_of_le_right u
  · rcases br with ⟨-, e | e⟩ | ⟨-, e | e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  · have h1 : 0 ≤ (1 - c) * (N - (b - i) * alpha) + c * (L + alpha - b) := by
      rw [show L + alpha - b = U - (b - i) by rw [eU, hx]; ring]; exact h16
    rw [eN'] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih.le W0.le) (show 0 ≤ 1 - c by linarith)
    linarith
  · rw [← hK, ← hV]
    have h1 := three
    rw [eN', hx] at h1
    have e : K * (i * alpha) = i * (b - V * T) := by rw [← eK]; ring
    have m1 : 0 ≤ i * (K * W' + V * T) :=
      mul_nonneg i0 (add_nonneg (mul_nonneg (by linarith) W0.le) (mul_nonneg V0.le T0.le))
    linarith
  · rw [← hV, eT]
    intro Vc
    have h1 := e11 Vc
    have mono : (h + c * (1 - h) - V) * ((1 - h) * (W' + L) - (h - i) * (alpha - W'))
        ≤ (h - i) * (1 - c) * (V * (T + alpha) + W' + R') := by
      have eR : R' = R + i * W - i * W' := by linear_combination G
      have co : 0 ≤ (1 - i) * (c - V + i * (1 - c)) :=
        mul_nonneg (by linarith) (by have := mul_nonneg i0 (show 0 ≤ 1 - c by linarith); linarith)
      have := mul_le_mul_of_nonneg_left wW co
      rw [eR]; linarith
    have tv : 0 < h + c * (1 - h) - V := by
      have := mul_nonneg h0.le (show 0 ≤ 1 - c by linarith)
      linarith
    obtain ⟨S', hS'⟩ : ∃ S', S' = (1 - c) * (V * (T + alpha) + W' + R') + (h + c * (1 - h) - V) * (alpha - W') := ⟨_, rfl⟩
    have k1 : (h + c * (1 - h) - V) * ((1 - h) * (W' + L)) ≤ (h - i) * S' := by
      rw [hS']; linarith
    have k0 : 0 ≤ (h + c * (1 - h) - V) * ((1 - h) * (W' + L)) :=
      mul_nonneg tv.le (mul_nonneg u0.le (by linarith))
    have S0 : 0 ≤ S' := nonneg_of_mul_nonneg_right (k0.trans k1) (by linarith)
    have k2 := mul_le_mul_of_nonneg_right (show h - i ≤ h by linarith) S0
    have k3 := k1.trans k2
    rw [hS'] at k3
    linarith
  · rw [eT]
    have h1 : (W' + (h + c * (1 - h)) * T) * L ≤ (W + (h + c * (1 - h)) * T) * L :=
      mul_le_mul_of_nonneg_right (by linarith) L0.le
    have h2 := mul_le_mul_of_nonneg_left wW (mul_nonneg c0.le x0.le)
    have h3 : c * i * (W' - T * (alpha - h - W')) ≤ c * h * max 0 (W' - T * (alpha - h - W')) := by
      refine (mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) _) (mul_nonneg c0.le i0)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih.le c0.le) (le_max_left _ _)
    have e : c * T * (R + i * W - i * (alpha - h)) = c * T * R' + c * i * (W' - T * (alpha - h - W')) - c * i * W' := by
      rw [← G]; ring
    have e' : c * x * W' = c * alpha * W' - c * i * W' := by rw [hx]; ring
    linarith


end MinimalityExtra.TricappedMiddleRange
