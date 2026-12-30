module

public import MinimalityExtra.StoppedWall

/-!
# A bipyramid over a pentagon with a stopped wall: a test of the shape alone

Proof of `BipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert`: the inequality in the two metric variables of
`BipyramidWithAStoppedWallIsLocallyRupert` follows from a few inequalities between the letters of the solid.

- `toward_boundary`: the surplus is smallest where the variable `x` is largest.
- `two_ends`: the surplus on that boundary is positive if it is positive at the two ends.
- `margin_pos`, `margin_neg`: the two signs of `c (1 - i) - d J`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace StoppedWallShape

/-- The quotient `(N - J t) / max t S` falls with `t`. -/
theorem toward_boundary {J N L S t T : ℝ} (J0 : 0 ≤ J) (S0 : 0 < S) (t0 : 0 < t) (tT : t ≤ T) (N0 : J * S ≤ N)
    (h : L * max T S < S * (N - J * T)) : L * max t S < S * (N - J * t) := by
  have T0 : 0 < T := t0.trans_le tT
  have hJ := mul_le_mul_of_nonneg_left tT J0
  have N1 : 0 ≤ N := (mul_nonneg J0 S0.le).trans N0
  rcases le_total T S with hT | hT
  · rw [max_eq_right hT] at h
    rw [max_eq_right (tT.trans hT)]
    nlinarith [mul_nonneg S0.le (sub_nonneg.2 hJ)]
  rw [max_eq_left hT] at h
  rcases le_total S t with ht | ht
  · rw [max_eq_left ht]
    have h1 := mul_lt_mul_of_pos_right h t0
    have h2 := mul_nonneg (mul_nonneg S0.le N1) (sub_nonneg.2 tT)
    have h3 : L * t * T < S * (N - J * t) * T := by nlinarith
    exact lt_of_mul_lt_mul_right h3 T0.le
  · rw [max_eq_right ht]
    have h1 : L * T < (S * (N / T) - S * J) * T := by
      have e : (S * (N / T) - S * J) * T = S * (N - J * T) := by field_simp
      rwa [e]
    have h2 := lt_of_mul_lt_mul_right h1 T0.le
    have h3 : S * (N / T) ≤ N := by
      rw [mul_div_assoc', div_le_iff₀ T0, mul_comm N]
      exact mul_le_mul_of_nonneg_right hT N1
    have h4 : L ≤ N - J * S := by
      have := mul_comm S J
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 S0.le
    have h6 : S * (N - J * S) ≤ S * (N - J * t) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left ht J0) _) S0.le
    refine lt_of_lt_of_le ?_ h6
    have h7 : L < N - J * S := by linarith
    calc L * S = S * L := mul_comm _ _
      _ < S * (N - J * S) := mul_lt_mul_of_pos_left h7 S0

/-- The inequality `L max (a h) (S β) < S (β g + B h)` at two values of `h` gives it in between. -/
theorem two_ends {L S a β g B h h0 n : ℝ} (S0 : 0 < S) (a0 : 0 < a) (β0 : 0 < β) (gB : g < 0 → 0 < B) (l : h0 ≤ h) (u : h ≤ n)
    (e0 : L * max (a * h0) (S * β) < S * (β * g + B * h0)) (e1 : L * max (a * n) (S * β) < S * (β * g + B * n)) :
    L * max (a * h) (S * β) < S * (β * g + B * h) := by
  have Sβ := mul_pos S0 β0
  -- affine functions of `h`
  have between : ∀ p q : ℝ, ∀ y z : ℝ, y ≤ h → h ≤ z → p * y < q → p * z < q → p * h < q := by
    intro p q y z yh hz hy hz'
    rcases le_total 0 p with hp | hp
    · exact (mul_le_mul_of_nonneg_left hz hp).trans_lt hz'
    · exact (mul_le_mul_of_nonpos_left yh hp).trans_lt hy
  rcases le_or_gt 0 L with L0 | L0
  · have key : ∀ y, L * max (a * y) (S * β) < S * (β * g + B * y) → (L * a - S * B) * y < S * β * g ∧ (-(S * B)) * y < S * β * g - L * (S * β) := by
      intro y hy
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (a * y) (S * β)) L0
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (a * y) (S * β)) L0
      constructor <;> linarith
    have c1 := between _ _ _ _ l u (key _ e0).1 (key _ e1).1
    have c2 := between _ _ _ _ l u (key _ e0).2 (key _ e1).2
    rw [mul_max_of_nonneg _ _ L0]
    exact max_lt (by linarith) (by linarith)
  rcases lt_or_ge g 0 with g0 | g0
  · have B0 := gB g0
    have h1 : L * max (a * h) (S * β) ≤ L * max (a * h0) (S * β) :=
      mul_le_mul_of_nonpos_left (max_le_max (mul_le_mul_of_nonneg_left l a0.le) le_rfl) L0.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left l B0.le) (β * g)) S0.le
    exact h1.trans_lt (e0.trans_le h2)
  have Sg : 0 ≤ S * β * g := mul_nonneg Sβ.le g0
  rcases le_total (S * β) (a * h) with past | before
  · -- after the stop
    have hp : 0 < h := by
      have : 0 < a * h := Sβ.trans_le past
      exact pos_of_mul_pos_right this a0.le
    have np : 0 < n := hp.trans_le u
    rw [max_eq_left (past.trans (mul_le_mul_of_nonneg_left u a0.le))] at e1
    rw [max_eq_left past]
    have h1 : (L * a - S * B) * n < S * β * g := by linarith
    have h2 : (L * a - S * B) * h < S * β * g := by
      rcases le_total 0 (L * a - S * B) with hp' | hp'
      · exact (mul_le_mul_of_nonneg_left u hp').trans_lt h1
      · rcases hp'.lt_or_eq with hp'' | hp''
        · exact (mul_neg_of_neg_of_pos hp'' hp).trans_le Sg
        · rw [hp''] at h1 ⊢; simpa using h1
    linarith
  · -- before the stop
    rw [max_eq_right before]
    have low : L * (S * β) < S * (β * g + B * h0) := by
      rwa [max_eq_right ((mul_le_mul_of_nonneg_left l a0.le).trans before)] at e0
    have c0 : (-(S * B)) * h0 < S * β * g - L * (S * β) := by linarith
    have goal : (-(S * B)) * h < S * β * g - L * (S * β) := by
      rcases le_total (S * β) (a * n) with past | before'
      · have hs : h ≤ S * β / a := by rw [le_div_iff₀ a0, mul_comm]; exact before
        have sn : S * β / a ≤ n := by rw [div_le_iff₀ a0, mul_comm n]; exact past
        have sp : 0 < S * β / a := div_pos Sβ a0
        have as : a * (S * β / a) = S * β := mul_div_cancel₀ _ a0.ne'
        rw [max_eq_left past] at e1
        have h1 : (L * a - S * B) * n < S * β * g := by linarith
        have h2 : (L * a - S * B) * (S * β / a) < S * β * g := by
          have neg : L * a - S * B < 0 ∨ 0 ≤ L * a - S * B := lt_or_ge _ _
          rcases neg with hn | hn
          · have np : 0 < n := sp.trans_le sn
            rcases g0.lt_or_eq with gp | gz
            · exact (mul_neg_of_neg_of_pos hn sp).trans (mul_pos Sβ gp)
            · rw [← gz, mul_zero]; exact mul_neg_of_neg_of_pos hn sp
          · exact (mul_le_mul_of_nonneg_left sn hn).trans_lt h1
        have c1 : (-(S * B)) * (S * β / a) < S * β * g - L * (S * β) := by
          have e : (L * a - S * B) * (S * β / a) = L * (S * β) - S * B * (S * β / a) := by
            rw [sub_mul, mul_assoc L, as]
          linarith
        exact between _ _ _ _ l hs c0 c1
      · rw [max_eq_right before'] at e1
        exact between _ _ _ _ l u c0 (by linarith)
    linarith

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R : ℝ}

/-- The two sides of the inequality for `X`, `Z`, `S`, when `d J ≤ c (1 - i)`. -/
theorem margin_pos {N P K Y W Zf t δ T M S a : ℝ} (S0 : 0 < S) (t0 : 0 < t) (P0 : 0 < P) (δt : δ * max t S = t * max t S - S * t)
    (id : M * Y = P * (Zf + W) + N * (T - t)) (hK : K = N * (a - T) - W * P) (h : K / P * max t S < S * Zf) :
    N * (t * (a - t)) + P * δ * Zf < M * (t * Y) := by
  have m0 : 0 < max t S := lt_of_lt_of_le S0 (le_max_right _ _)
  have h1 : K * max t S < P * (S * Zf) := by
    have := mul_lt_mul_of_pos_left h P0
    rwa [← mul_assoc, mul_div_cancel₀ _ P0.ne'] at this
  have h2 := mul_lt_mul_of_pos_left h1 t0
  have e : (M * (t * Y) - (N * (t * (a - t)) + P * δ * Zf)) * max t S = t * (P * (S * Zf)) - t * (K * max t S) := by
    linear_combination (t * max t S) * id - (P * Zf) * δt + (t * max t S) * hK
  have : 0 < (M * (t * Y) - (N * (t * (a - t)) + P * δ * Zf)) * max t S := by rw [e]; linarith
  exact sub_pos.1 (pos_of_mul_pos_left this m0.le)

/-- The two sides of the inequality for `X`, `Z`, `S`, when `c (1 - i) < d J`. -/
theorem margin_neg {P M Y Zf t δ Sa e a J : ℝ} (P0 : 0 < P) (M0 : 0 < M) (S0 : 0 ≤ Sa) (t0 : 0 < t) (ta : t ≤ a) (δ0 : δ = max 0 (t - Sa))
    (Y0 : 0 < Y) (Ze : Sa < t → Zf ≤ J * e) (h : J * max 0 (a - Sa) * e * P < a * M * Y) : P * δ * Zf < M * (t * Y) := by
  have R0 : 0 < M * (t * Y) := mul_pos M0 (mul_pos t0 Y0)
  rcases le_or_gt t Sa with ht | ht
  · rw [δ0, max_eq_left (sub_nonpos.2 ht), mul_zero, zero_mul]; exact R0
  have δp : δ = t - Sa := by rw [δ0, max_eq_right (sub_pos.2 ht).le]
  have δ1 : 0 < δ := δp ▸ sub_pos.2 ht
  rcases le_or_gt Zf 0 with z | z
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos P0 δ1).le z).trans_lt R0
  have aS : 0 ≤ a - Sa := by linarith
  have a0 : 0 < a := t0.trans_le ta
  have h1 : δ * a ≤ t * max 0 (a - Sa) := by
    rw [max_eq_right aS, δp]
    nlinarith [mul_le_mul_of_nonneg_right ta S0]
  have h2 := Ze ht
  have h3 : (P * δ * Zf) * a ≤ (P * (t * max 0 (a - Sa))) * (J * e) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left h1 P0.le) h2 z.le (mul_nonneg P0.le (mul_nonneg t0.le (le_max_left _ _)))
    linarith
  have h4 := mul_lt_mul_of_pos_left h t0
  have h5 : (P * δ * Zf) * a < (M * (t * Y)) * a := by linarith
  exact lt_of_mul_lt_mul_right h5 a0.le

/-- The inequality for `X`, `Z`, `S` from the inequalities for the shape. -/
theorem margin (W : StoppedWall.Ring x U V a b m i d f J c k) (e1 : J * H + c * s0 + k = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (mb : b * s1 < m)
    (v1 : 0 < b * (1 - i) - d * (a - 1)) (S38 : b * s0 ≤ H + m) (fr : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (hR : (1 - i) * R = f - d * s1)
    (pos : d * J ≤ c * (1 - i) → ∀ h : ℝ, h = max 0 (m - b * s0) ∨ h = m - b * s1 →
      ((c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * (b * (1 - i) + d)) * b * max (a * h) ((H + m - b * s0) * (a - 1)) <
        (b * (1 - i) + d) * (H + m - b * s0) * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h))
    (neg : c * (1 - i) < d * J →
      J * max 0 (a - (H + m - b * s0)) * (R - H + b * (s0 - s1)) * ((a - 1) * (b * (1 - i) + d)) <
        a * (b * J + c) * ((1 - i) * ((a - 1) * R - m + b * s1))) :
    StoppedWall.Margin a b m i d f J c k H s0 s1 := by
  intro X Z Sv bS X0 XZ Z1 Z0 s1S Ss aZ
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have j0 : 0 < 1 - i := sub_pos.2 (iJ.trans J1)
  have J0 : 0 < J := i0.trans iJ
  -- `R > 1`, from the face `015`
  have R1 : 1 < R := by
    have h0 := W.a0
    have l3 := ((h0 0 (by simp)) 3).2 (by simp)
    have l6 := ((h0 0 (by simp)) 6).2 (by simp)
    have eA := congrArg (fun y => ⟪U 0, y⟫) W.hA
    have eB := congrArg (fun y => ⟪U 0, y⟫) W.hB
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right] at eA eB
    have h5 : ⟪U 0, x 5⟫ = ⟪U 0, x 0⟫ := ((h0 0 (by simp)) 5).1 (by simp)
    have h1 : ⟪U 0, x 1⟫ = ⟪U 0, x 0⟫ := ((h0 0 (by simp)) 1).1 (by simp)
    obtain ⟨u, hu⟩ : ∃ u, u = ⟪U 0, x 0⟫ - ⟪U 0, x 3⟫ := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = ⟪U 0, x 6⟫ - ⟪U 0, x 3⟫ := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = ⟪U 0, x 4⟫ - ⟪U 0, x 3⟫ := ⟨_, rfl⟩
    rw [h5, ← hu, ← he, ← hg] at eA
    rw [h1, h5, ← hu, ← he, ← hg] at eB
    have u0 : 0 < u := by rw [hu]; linarith
    have gu : g < u := by rw [hg, hu]; linarith
    have key : g * (c * f + d * k) = u * (c * (1 - i) + d * (1 - J)) := by linear_combination (-d) * eA - c * eB
    have f0 : 0 < f := by
      have : 0 < b * f := (mul_pos d0 m0).trans (sub_pos.1 L0)
      exact pos_of_mul_pos_right this b0.le
    have cfdk : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
    have Δ0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    have lt : c * (1 - i) + d * (1 - J) < c * f + d * k := by
      have h1 : u * (c * (1 - i) + d * (1 - J)) < u * (c * f + d * k) := key ▸ mul_lt_mul_of_pos_right gu cfdk
      exact lt_of_mul_lt_mul_left h1 u0.le
    have eR : (1 - i) * ((c * (1 - i) + d * (1 - J)) * R) = (1 - i) * (c * f + d * k) := by
      linear_combination (c * (1 - i) + d * (1 - J)) * hR - d * es
    have eR' := mul_left_cancel₀ j0.ne' eR
    have : (c * (1 - i) + d * (1 - J)) * 1 < (c * (1 - i) + d * (1 - J)) * R := by rw [eR', mul_one]; exact lt
    exact lt_of_mul_lt_mul_left this Δ0.le
  have hR2 : (1 - J) * R = k + c * s1 := by
    have : (1 - i) * ((1 - J) * R) = (1 - i) * (k + c * s1) := by linear_combination (1 - J) * hR - es
    exact mul_left_cancel₀ j0.ne' this
  obtain ⟨t, ht⟩ : ∃ t, t = a * Z := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = t - X := ⟨_, rfl⟩
  have eSv : Sv = (m - h) / b := by
    rw [eq_div_iff b0.ne', hh, ht]; linear_combination bS
  have hs : h = m - b * Sv := by rw [hh, ht]; linear_combination bS
  have hn : h ≤ m - b * s1 := by rw [hs]; linarith [mul_le_mul_of_nonneg_left s1S b0.le]
  have hn0 : m - b * s0 ≤ h := by rw [hs]; linarith [mul_le_mul_of_nonneg_left Ss b0.le]
  have t0 : 0 < t := ht ▸ mul_pos a0 Z0
  have h0' : 0 ≤ h := by
    have : X ≤ t := by
      rw [ht]
      have a1 : 1 ≤ a := by
        by_contra hc
        have h1 := mul_le_mul_of_nonneg_left Z1.le (sub_pos.2 (not_le.1 hc)).le
        linarith
      exact XZ.trans (le_mul_of_one_le_left Z0.le a1)
    rw [hh]; linarith
  have hβ : h < a - 1 := by rw [hh, ht]; exact aZ
  have β0 : 0 < a - 1 := h0'.trans_lt hβ
  have ta : t ≤ a := ht ▸ mul_le_of_le_one_right a0.le Z1.le
  have Xh : X * (a - 1) ≤ h := by
    have : a * X ≤ t := ht ▸ mul_le_mul_of_nonneg_left XZ a0.le
    rw [hh]; linarith
  obtain ⟨Sa, hSa⟩ : ∃ Sa, Sa = H + m - b * s0 := ⟨_, rfl⟩
  have Sa0 : 0 ≤ Sa := by rw [hSa]; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = b * (1 - i) + d := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ add_pos (mul_pos b0 j0) d0
  have M0 : 0 < b * J + c := add_pos (mul_pos b0 J0) c0
  obtain ⟨Zf, hZf⟩ : ∃ Zf, Zf = 1 - J * X - c * Sv - k := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = f - d / b * m + d / b * (a * Z - X) - (1 - i) * X := ⟨_, rfl⟩
  have eδ : a * Z - m - (H - b * s0) = t - Sa := by rw [ht, hSa]; ring
  have id : (b * J + c) * Y = P * (Zf + (R - 1)) + (c * (1 - i) - d * J) * ((R + m - b * s1) - t) := by
    have eY : Y = f - d / b * (m - h) - (1 - i) * X := by rw [hY, hh, ht]; ring
    have b1' := b0.ne'
    have eY' : b * Y = b * f - d * (m - h) - b * (1 - i) * X := by rw [eY]; field_simp
    have eZ : b * Zf = b * (1 - J * X - k) - c * (m - h) := by rw [hZf, eSv]; field_simp; ring
    refine mul_left_cancel₀ b1' ?_
    rw [hh] at eY' eZ
    rw [hP]
    linear_combination (b * J + c) * eY' - (b * (1 - i) + d) * eZ - b * (b * J + c) * hR - b * (b * (1 - i) + d) * hR2
  have e2 : a ^ 2 * Z * (1 - Z) = t * (a - t) := by rw [ht]; ring
  have eP : (1 - i + d / b) * b = P := by rw [hP]; field_simp
  rw [← hY, ← hZf, e2, eδ, eP, ← ht]
  rcases le_or_gt (d * J) (c * (1 - i)) with κ | κ
  · rw [max_eq_left (sub_nonneg.2 κ)]
    obtain ⟨K, hK⟩ : ∃ K, K = (c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * P := ⟨_, rfl⟩
    rcases Sa0.eq_or_lt with Se | Sa0
    · have K0 : K < 0 := by
        have hn' : 0 < m - b * s1 := sub_pos.2 mb
        have p := pos κ _ (Or.inr rfl)
        rw [← hP, ← hSa, ← hK, ← Se] at p
        simp only [zero_mul, mul_zero] at p
        have mx : 0 < max (a * (m - b * s1)) 0 := lt_max_of_lt_left (mul_pos a0 hn')
        by_contra! c'
        exact absurd p (not_lt.2 (mul_nonneg (mul_nonneg c' b0.le) mx.le))
      rw [← Se, sub_zero, max_eq_right t0.le]
      have h1 : K = (c * (1 - i) - d * J) * ((a - t) - ((R + m - b * s1) - t)) - (R - 1) * P := by rw [hK]; ring
      have h2 := mul_neg_of_neg_of_pos K0 t0
      rw [h1] at h2
      linear_combination h2 - t * id
    refine margin_pos (S := Sa) (T := R + m - b * s1) (W := R - 1) (K := K) (a := a) Sa0 t0 P0 ?_ id
      (by rw [hK]; ring) ?_
    · rcases le_total t Sa with hc | hc
      · rw [max_eq_left (sub_nonpos.2 hc), max_eq_right hc]; ring
      · rw [max_eq_right (sub_nonneg.2 hc), max_eq_left hc]; ring
    -- the two ends
    obtain ⟨g, hg⟩ : ∃ g, g = 1 - k - c / b * m := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = c / b * (a - 1) - J := ⟨_, rfl⟩
    have ends : ∀ y, y = max 0 (m - b * s0) ∨ y = m - b * s1 →
        K / P * max (a * y) (Sa * (a - 1)) < Sa * ((a - 1) * g + B * y) := by
      intro y hy
      have p := pos κ y hy
      rw [← hP, ← hSa, ← hK] at p
      have e : P * Sa * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * y) = (P * b) * (Sa * ((a - 1) * g + B * y)) := by
        rw [hg, hB]; field_simp
      rw [e] at p
      refine lt_of_mul_lt_mul_left ?_ (mul_pos P0 b0).le
      have e' : P * b * (K / P * max (a * y) (Sa * (a - 1))) = K * b * max (a * y) (Sa * (a - 1)) := by field_simp
      rw [e']; exact p
    have gB : g < 0 → 0 < B := by
      intro g0
      have h1 : b * g = b * (1 - k) - c * m := by rw [hg]; field_simp
      have h2 : b * B = c * (a - 1) - b * J := by rw [hB]; field_simp
      have h3 := mul_neg_of_pos_of_neg b0 g0
      have h4 : b * (1 - J) * (R - 1) = b * (k + J - 1) + b * c * s1 := by linear_combination b * hR2
      have h5 : 0 ≤ b * (1 - J) * (R - 1) := mul_nonneg (mul_nonneg b0.le (sub_pos.2 J1).le) (sub_pos.2 R1).le
      have h6 := mul_le_mul_of_nonneg_left mb.le c0.le
      have : 0 < b * B := by linarith
      exact pos_of_mul_pos_right this b0.le
    have hmid := two_ends (L := K / P) (S := Sa) (a := a) (β := a - 1) (g := g) (B := B) (h := h) Sa0 a0 β0 gB (max_le h0' hn0) hn
      (ends _ (Or.inl rfl)) (ends _ (Or.inr rfl))
    -- from the boundary into the domain
    obtain ⟨Nn, hN⟩ : ∃ Nn, Nn = g + (J + c / b) * h := ⟨_, rfl⟩
    have eZf : Zf = Nn - J * t := by
      rw [hZf, hN, hg, eSv, hh]; field_simp; ring
    have eg : g = J * H - c / b * (m - b * s0) := by
      have : c / b * (m - b * s0) = c / b * m - c * s0 := by field_simp
      rw [this, hg]; linear_combination -e1
    have NS : J * Sa ≤ Nn := by
      have h1 := mul_le_mul_of_nonneg_left hn0 (div_pos c0 b0).le
      have h2 := mul_le_mul_of_nonneg_left hn0 J0.le
      have e : J * Sa = J * H + J * (m - b * s0) := by rw [hSa]; ring
      rw [hN, eg, e]; linarith
    obtain ⟨T, hT⟩ : ∃ T, T = a * h / (a - 1) := ⟨_, rfl⟩
    have tT : t ≤ T := by
      rw [hT, le_div_iff₀ β0]
      have := mul_le_mul_of_nonneg_left Xh a0.le
      have e : t = h + X := by rw [hh]; ring
      have h1 : a * X ≤ t := ht ▸ mul_le_mul_of_nonneg_left XZ a0.le
      nlinarith
    rw [eZf]
    refine toward_boundary J0.le Sa0 t0 tT NS ?_
    have eT : (a - 1) * T = a * h := by rw [hT, mul_div_cancel₀ _ β0.ne']
    have em : (a - 1) * max T Sa = max (a * h) (Sa * (a - 1)) := by
      rw [mul_max_of_nonneg _ _ β0.le, eT, mul_comm (a - 1) Sa]
    have eN : (a - 1) * (Nn - J * T) = (a - 1) * g + B * h := by
      rw [mul_sub, mul_left_comm (a - 1) J, eT, hN, hB]; ring
    refine lt_of_mul_lt_mul_left ?_ β0.le
    rw [mul_left_comm (a - 1) (K / P), em, mul_left_comm (a - 1) Sa, eN]
    exact hmid
  · rw [max_eq_right (sub_nonpos.2 κ.le), zero_mul, zero_add]
    have n' := neg κ
    rw [← hP, ← hSa] at n'
    have T0 : 0 < a - 1 - m + b * s1 := by
      have h4 : b * (1 - J) * (R - 1) = b * (k + J - 1) + b * c * s1 := by linear_combination b * hR2
      have h5 : 0 ≤ b * (1 - J) * (R - 1) := mul_nonneg (mul_nonneg b0.le (sub_pos.2 J1).le) (sub_pos.2 R1).le
      have : 0 < c * (a - 1 - m + b * s1) := by linarith
      exact pos_of_mul_pos_right this c0.le
    have Q0 : 0 < (a - 1) * R - m + b * s1 := by
      have := mul_nonneg β0.le (sub_pos.2 R1).le
      linarith
    -- `Y` is at least its value at the far corner
    have low : (1 - i) * ((a - 1) * R - m + b * s1) ≤ (a - 1) * Y := by
      have eY : b * Y = b * f - d * (m - h) - b * (1 - i) * X := by
        have e : Y = f - d / b * (m - h) - (1 - i) * X := by rw [hY, hh, ht]; ring
        rw [e]; field_simp
      have ef : f = (1 - i) * R + d * s1 := by linear_combination -hR
      have h1 := mul_le_mul_of_nonneg_left Xh (mul_nonneg b0.le j0.le)
      have h2 := mul_nonneg v1.le (sub_nonneg.2 hn)
      have : b * ((1 - i) * ((a - 1) * R - m + b * s1)) ≤ b * ((a - 1) * Y) := by
        have e : b * ((a - 1) * Y) = (a - 1) * (b * f - d * (m - h) - b * (1 - i) * X) := by rw [← eY]; ring
        rw [e, ef]; linarith
      exact le_of_mul_le_mul_left this b0
    have Y0 : 0 < Y := by
      have := (mul_pos j0 Q0).trans_le low
      exact pos_of_mul_pos_right this β0.le
    refine margin_neg (e := R - H + b * (s0 - s1)) (a := a) (J := J) (Sa := Sa) P0 M0 Sa0 t0 ta rfl Y0 (fun hc => ?_) ?_
    · have hx : H - b * (s0 - s1) ≤ X := by
        have e : X = t - h := by rw [hh]; ring
        rw [hSa] at hc
        linarith
      have h1 := mul_le_mul_of_nonneg_left (show R - X ≤ R - H + b * (s0 - s1) by linarith) J0.le
      have h2 := mul_le_mul_of_nonneg_left s1S c0.le
      have : Zf ≤ J * (R - X) := by rw [hZf]; linarith
      linarith
    · have h1 := mul_le_mul_of_nonneg_left low (mul_nonneg a0.le M0.le)
      refine lt_of_mul_lt_mul_left ?_ β0.le
      linarith


end StoppedWallShape

theorem bipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert : BipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert := by
  intro x U V a b m i d f J c k H s0 s1 R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es La mb v1 b1' Jc K S38 deg km fd Im fr hR pos neg A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact bipyramidWithAStoppedWallIsLocallyRupert x U V a b m i d f J c k H s0 s1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 e1 e2 es La mb v1 b1' Jc K S38 deg km fd Im fr
    (StoppedWallShape.margin W e1 es mb K S38.le fr hR pos neg) A

namespace StoppedWallShape

/-- The solid `StoppedWall.exX` also satisfies the hypotheses of `BipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert`, with `R = 39/35`. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (StoppedWall.exX j)) := by
  refine bipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert StoppedWall.exX StoppedWall.exU StoppedWall.exV (7/4) (9/8) (3/4) (1/4) (1/8) (7/8) (3/8) (5/8) (1/2) (9/13) (5/13) (11/35) (39/35)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?pos ?neg A
  case u0 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine StoppedWall.outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine StoppedWall.outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine StoppedWall.outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine StoppedWall.outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine StoppedWall.outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [StoppedWall.exX, StoppedWall.exV, PiLp.inner_apply, Fin.sum_univ_three]
  case hm =>
    ext l
    fin_cases l <;> norm_num [StoppedWall.exX]
  case hA =>
    ext l
    fin_cases l <;> norm_num [StoppedWall.exX]
  case hB =>
    ext l
    fin_cases l <;> norm_num [StoppedWall.exX]
  case pos =>
    intro _ h hh
    rcases hh with rfl | rfl <;> norm_num [max_def]
  case neg =>
    intro hc
    norm_num at hc

end StoppedWallShape

end MinimalityExtra
