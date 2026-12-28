module

public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.ApexEdgeHeights

/-!
# A bipyramid over a pentagon: five rows with constant weights

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`. A view is
`view x α β γ = α p + β e + γ g`.

- `identity`: the weighted sum of the five rows depends only on `p·g` and `e·g`, affinely.
- `neg_quad`: an affine function that is negative at the four corners of a trapezoid is negative in it.
- `rows_apde`: two rows of the outline `0 5 3 4`.
- `rows_apcq`: two rows of the outline `0 5 2 6`, from the crossing of the diagonals `56` and `02` (`cross_apcq`).
- `rows_P`, `rows_four`: the closures of the views of `rows_apcq`.
- `isLocallyRupert_of_rows`: the theorem for one solid. `linear_of_rows`: for every linear image.
- `linear_of_four_rows`: without the row of `rows_four`, with explicit weights.
- `ex_isLocallyRupert`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace FourRows

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (Core Values view view_pos view_neg ne_zero_of_pos injective small limit quad_front continuous_view)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N : ℝ}

/-! ### The algebra -/

/-- The scalar product of two views in the Gram numbers of `p`, `e`, `g`, with `g·g = 1`. -/
def gram (P pe x ee eg α β γ α' β' γ' : ℝ) : ℝ :=
  α * α' * P + β * β' * ee + γ * γ' + (α * β' + β * α') * pe + (α * γ' + γ * α') * x + (β * γ' + γ * β') * eg

/-- The weighted sum of the five rows. `ν = n / R` with `n = m - b s1`, and `κ = (1 - c) / b`. -/
theorem identity {P pe x ee eg a b m J c k R s1 ν κ l pp τ sig lam W : ℝ} (hm : m = ν * R + b * s1) (hc : c = 1 - κ * b)
    (hk : k = (1 - J) * R - c * s1) (e1 : (a - 1) * pp + l * τ = ν * J + sig * (1 + lam))
    (e2 : (1 + l) * τ = (1 + ν) * J - ν * κ - pp - sig) :
    pp * gram P pe x ee eg 1 (-b) (m + W) (a - 1) b (-m) + gram P pe x ee eg ν b (-m) (-J) (1 - c) (-k) +
        τ * gram P pe x ee eg l b (-m) 1 0 0 + sig * gram P pe x ee eg (1 + lam) (-b) m (-1) b (a - m) +
        (pp + sig - κ) * gram P pe x ee eg 0 b (-(b * s1)) 0 b (-(b * s1)) =
      ν * R * ((1 - J) * R - s1 - pp * (ν * R + W) + sig * (a - ν * R)) +
        (pp * (a - 1) * W - ν * ((1 - J) * R - s1 - ν * R * κ) + sig * a * (1 + lam)) * x +
        (pp * (2 * (ν * R) + W) - ((1 - J) * R - s1) - ν * R * κ + sig * (2 * (ν * R) - a)) * (b * (eg - s1)) := by
  subst hk hc hm
  unfold gram
  linear_combination P * e1 + (b * pe - (ν * R + b * s1) * x) * (e2 - e1)

theorem neg_between {A s t X : ℝ} (h0 : A < 0) (h1 : A + s * X < 0) (t0 : 0 ≤ t) (tX : t ≤ X) : A + s * t < 0 := by
  rcases le_total s 0 with h | h
  · have := mul_nonpos_of_nonpos_of_nonneg h t0
    linarith
  · have := mul_le_mul_of_nonneg_left tX h
    linarith

/-- The four vertex inequalities. `β = a - 1`. -/
theorem neg_quad {β n d0 c0 cx cD x D : ℝ} (β0 : 0 < β) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (Dd : D ≤ d0) (xD : β * x + D ≤ n)
    (E1 : c0 < 0) (E2 : c0 + d0 * cD < 0) (E3 : c0 + n / β * cx < 0) (E4 : c0 + d0 * cD + (n - d0) / β * cx < 0) :
    c0 + cx * x + cD * D < 0 := by
  have h0 : c0 + cD * D < 0 := neg_between E1 (by linarith) D0 Dd
  have h1 : (c0 + n / β * cx) + (cD - cx / β) * D < 0 := by
    refine neg_between E3 ?_ D0 Dd
    have e : c0 + n / β * cx + (cD - cx / β) * d0 = c0 + d0 * cD + (n - d0) / β * cx := by ring
    rw [e]; exact E4
  have xX : x ≤ (n - D) / β := by rw [le_div_iff₀ β0]; linarith
  have h2 : (c0 + cD * D) + cx * ((n - D) / β) < 0 := by
    have e : (c0 + cD * D) + cx * ((n - D) / β) = (c0 + n / β * cx) + (cD - cx / β) * D := by ring
    rw [e]; exact h1
  have := neg_between h0 h2 x0 xX
  linarith

/-! ### The outline `0 5 3 4` -/

/-- Two rows of the outline `0 5 3 4`, at the view `λ p + b e - m g`. -/
theorem rows_apde (W : Core x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N)
    (hL : ¬ IsLocallyRupert (univ.image x)) (n0 : b * s1 < m) {I lam : ℝ} (hI : I * J = 1 - c - k)
    (hW : 0 ≤ b - m - I) (hF : (1 - b) * k + (b - I) * (1 - J - c) < 0) (h3 : R * (b - m) < (m - b * s1) * (-I))
    (I0 : I < 0) (l0 : 0 ≤ lam) (l1 : R * lam ≤ m - b * s1) (l2 : I * lam + b - m ≤ 0) :
    0 ≤ ⟪view x lam b (-m), x 4 - x 0⟫ ∧ 0 ≤ ⟪view x lam b (-m), x 5 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have c0 := W.c0
  have R0 : 0 < R := by
    have h := W.values.1
    linarith
  have bb : b ≠ 0 := b0.ne'
  have eI : (1 - c - k) / J = I := by rw [← hI, mul_div_cancel_right₀ _ J0.ne']
  -- a strictly interior point of the segment
  obtain ⟨z, z0, z1, z2⟩ : ∃ z, 0 < z ∧ R * z < m - b * s1 ∧ I * z + b - m < 0 := by
    have nI : 0 < -I := neg_pos.2 I0
    have q : max 0 ((b - m) / (-I)) < (m - b * s1) / R := by
      refine max_lt (div_pos (sub_pos.2 n0) R0) ?_
      rw [div_lt_div_iff₀ nI R0]; linarith
    obtain ⟨z, q1, q2⟩ := exists_between q
    refine ⟨z, (le_max_left _ _).trans_lt q1, ?_, ?_⟩
    · rw [lt_div_iff₀ R0] at q2; linarith
    · have h := (le_max_right _ _).trans_lt q1
      rw [div_lt_iff₀ nI] at h; linarith
  obtain ⟨η, η0, η1, η2⟩ : ∃ η, 0 < η ∧ η < -(I * z + b - m) ∧ η < m - b * s1 - R * z := by
    obtain ⟨η, h0, h1⟩ := exists_between (lt_min (show 0 < -(I * z + b - m) by linarith) (show 0 < m - b * s1 - R * z by linarith))
    exact ⟨η, h0, h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  have two : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x ((1 - t) * lam + t * z) b (-(m - t * η)), x 4 - x 0⟫ ∧
      0 ≤ ⟪view x ((1 - t) * lam + t * z) b (-(m - t * η)), x 5 - x 3⟫ := by
    have A1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t := small (by fun_prop) (by norm_num)
    have A2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < m - t * η := small (by fun_prop) (by simpa using m0)
    filter_upwards [A1, A2, self_mem_nhdsWithin] with t a1 a2 (t0 : 0 < t)
    obtain ⟨L, hLd⟩ : ∃ L, L = (1 - t) * lam + t * z := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = m - t * η := ⟨_, rfl⟩
    rw [← hLd, ← hM]
    have M0 : 0 < M := hM ▸ a2
    have Lp : 0 < L := hLd ▸ add_pos_of_nonneg_of_pos (mul_nonneg a1.le l0) (mul_pos t0 z0)
    have Mm : M ≤ m := by rw [hM]; linarith [mul_pos t0 η0]
    have s0' : R * L + s1 * b + -M < 0 := by
      have h1 := mul_le_mul_of_nonneg_left l1 a1.le
      have h2 := mul_pos t0 (show 0 < m - b * s1 - R * z - η by linarith)
      rw [hLd, hM]; linarith
    have s4 : I * L + b + -M < 0 := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos a1.le l2
      have h2 := mul_pos t0 (show 0 < -(I * z + b - m) - η by linarith)
      rw [hLd, hM]; linarith
    have U4 : 0 < L + b + (1 - J - c) / k * -M := by
      have h : (1 - J - c) / k * M < b := by
        rcases le_or_gt ((1 - J - c) / k) 0 with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg h M0.le).trans_lt b0
        · have h1 := mul_le_mul_of_nonneg_left (show M ≤ b - I by linarith) h.le
          have h2 : (1 - J - c) / k * (b - I) < b - 1 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ k0]; linarith
          linarith
      linarith
    obtain ⟨w, hw⟩ : ∃ w, w = view x L b (-M) := ⟨_, rfl⟩
    have p0 : ⟪U 0, w⟫ < 0 := hw ▸ view_neg Vl.u0 s0'
    have p2 : ⟪U 2, w⟫ < 0 := by
      rw [hw]; refine view_neg Vl.u2 ?_
      rw [neg_mul, div_mul_cancel₀ _ bb, hM]; linarith [mul_pos t0 η0]
    have p3 : 0 < ⟪U 3, w⟫ := hw ▸ view_pos Vl.u3 (by linarith)
    have p4 : 0 < ⟪U 4, w⟫ := hw ▸ view_pos Vl.u4 U4
    have q3 : ⟪V 3, w⟫ < 0 := hw ▸ view_neg Vl.v3 (by linarith)
    have q4 : ⟪V 4, w⟫ < 0 := hw ▸ view_neg Vl.v4 (by rw [eI]; exact s4)
    have ho : HasOutline x w ![0, 5, 3, 4] := by
      refine outline_of Wr (ne_zero_of_pos p3) _ ![4, 3, 3, 4] ![0, 2, 8, 9] (fun j => ?_) (fun j => ?_) (by decide)
      · fin_cases j
        exacts [p4, p3, p3, p4]
      · fin_cases j
        exacts [p0, p2, q3, q4]
    -- the diagonal `53` crosses `04` in front
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (L + b + M * (J + c) / k)⁻¹ := ⟨_, rfl⟩
    have den : 0 < L + b + M * (J + c) / k := add_pos (add_pos Lp b0) (div_pos (mul_pos M0 (add_pos J0 c0)) k0)
    have τ0 : 0 < τ := hτ ▸ inv_pos.2 den
    have eτ : τ * (L + b + M * (J + c) / k) = 1 := by rw [hτ, inv_mul_cancel₀ den.ne']
    obtain ⟨u, hu⟩ : ∃ u, u = τ * M / k := ⟨_, rfl⟩
    have u0 : 0 ≤ u := hu ▸ div_nonneg (mul_nonneg τ0.le M0.le) k0.le
    have u1 : u ≤ 1 := by
      have h := mul_nonneg τ0.le U4.le
      have e : τ * (L + b + (1 - J - c) / k * -M) = τ * (L + b + M * (J + c) / k) - τ * M / k := by field_simp; ring
      rw [e, eτ, ← hu] at h
      linarith
    have es : u * (J + c) + τ * (L + b) = 1 := by rw [← eτ, hu]; field_simp; ring
    have uk : u * k = τ * M := by rw [hu, div_mul_cancel₀ _ k0.ne']
    obtain ⟨l, hl⟩ : ∃ l, l = u * J + τ * L := ⟨_, rfl⟩
    have el : 1 - l = u * c + τ * b := by rw [hl]; linear_combination -es
    have l0' : 0 ≤ l := hl ▸ add_nonneg (mul_nonneg u0 J0.le) (mul_nonneg τ0.le Lp.le)
    have l1' : l ≤ 1 := sub_nonneg.1 (el ▸ add_nonneg (mul_nonneg u0 c0.le) (mul_nonneg τ0.le b0.le))
    have cross : l • x 5 + (1 - l) • x 4 - (u • x 0 + (1 - u) • x 3) = τ • w := by
      have e : l • x 5 + (1 - l) • x 4 - (u • x 0 + (1 - u) • x 3) =
          l • (x 5 - x 3) + (1 - l) • (x 4 - x 3) - u • (x 0 - x 3) := by module
      rw [e, W.hA, hw, view, el, hl]
      match_scalars
      all_goals first | ring1 | linear_combination uk | linear_combination -uk
    have F := quad_front (r := ![0, 5, 3, 4]) (injective Wr) (by decide) ho hL l0' l1' u0 u1 τ0 cross
    change max ⟪x 0, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 4, w⟫ at F
    obtain ⟨F1, F2⟩ := max_le_iff.1 F
    rw [← hw]
    exact ⟨SweepThroughAFace.rise (F1.trans (min_le_right _ _)), SweepThroughAFace.rise (F2.trans (min_le_left _ _))⟩
  have cont : Continuous fun t => view x ((1 - t) * lam + t * z) b (-(m - t * η)) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have l1 := limit cont (two.mono fun _ h => h.1)
  have l2 := limit cont (two.mono fun _ h => h.2)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at l1 l2
  exact ⟨l1, l2⟩

/-! ### The outline `0 5 2 6` -/

/-- At the view `(1 + ε) p - b e + (m + w) g` the diagonal `56` passes above `02`. -/
theorem cross_apcq {p e g : ℝ³} {a b m J c k ε w : ℝ} (a0 : 0 < a) (b0 : 0 < b) (m0 : 0 < m) (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k)
    (ε0 : 0 ≤ ε) (w0 : 0 ≤ w) (t1 : 0 < c * (a - 1 - m) + b * (1 - J - k)) (t2 : b * (1 - J - k) ≤ c * m) :
    ∃ l u t : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧ 0 < t ∧
      l • p + (1 - l) • g - (u • (J • p + c • e + k • g) + (1 - u) • (a⁻¹ • (p - b • e + m • g))) =
        t • ((1 + ε) • p + (-b) • e + (m + w) • g) := by
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + ε + m + w := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; linarith
  have D0 : 0 < a * (b * (J + k) + c * M) + b * (ε + w) :=
    add_pos_of_pos_of_nonneg (mul_pos a0 (add_pos (mul_pos b0 (add_pos J0 k0)) (mul_pos c0 M0))) (mul_nonneg b0.le (add_nonneg ε0 w0))
  obtain ⟨u, hu⟩ : ∃ u, u = b * (a + ε + w) / (a * (b * (J + k) + c * M) + b * (ε + w)) := ⟨_, rfl⟩
  have eu : u * (a * (b * (J + k) + c * M) + b * (ε + w)) = b * (a + ε + w) := by rw [hu, div_mul_cancel₀ _ D0.ne']
  have u0 : 0 ≤ u := hu ▸ div_nonneg (mul_nonneg b0.le (by linarith)) D0.le
  have u1 : u ≤ 1 := by
    rw [hu, div_le_one D0]
    have h : b * (1 - J - k) ≤ c * M := t2.trans (mul_le_mul_of_nonneg_left (by rw [hM]; linarith) c0.le)
    have h' := mul_le_mul_of_nonneg_left h a0.le
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (u * a * c - (1 - u) * b) / (a * b) := ⟨_, rfl⟩
  have et : t * (a * b) = u * a * c - (1 - u) * b := by rw [ht, div_mul_cancel₀ _ (mul_pos a0 b0).ne']
  have t0 : 0 < t := by
    have h : (u * a * c - (1 - u) * b) * (a * (b * (J + k) + c * M) + b * (ε + w)) = a * b * (c * (a - 1 - m) + b * (1 - J - k)) := by
      linear_combination (a * c + b) * eu - a * b * c * hM
    have h' : 0 < (u * a * c - (1 - u) * b) * (a * (b * (J + k) + c * M) + b * (ε + w)) := h ▸ mul_pos (mul_pos a0 b0) t1
    rw [ht]; exact div_pos (pos_of_mul_pos_left h' D0.le) (mul_pos a0 b0)
  obtain ⟨l, hl⟩ : ∃ l, l = u * J + (1 - u) * a⁻¹ + t * (1 + ε) := ⟨_, rfl⟩
  have el : 1 - l = u * k + (1 - u) * m * a⁻¹ + t * (m + w) := by
    have h : (a * b) * (1 - l - (u * k + (1 - u) * m * a⁻¹ + t * (m + w))) = 0 := by
      have e : (a * b) * (1 - l - (u * k + (1 - u) * m * a⁻¹ + t * (m + w))) =
          a * b - u * a * b * (J + k) - (1 - u) * b * (1 + m) - t * (a * b) * M := by
        rw [hl, hM]; field_simp; ring
      rw [e, et]; linear_combination -eu + b * (1 - u) * hM
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_pos a0 b0).ne')
  have v0 : 0 ≤ 1 - u := sub_nonneg.2 u1
  have l0 : 0 ≤ l := hl ▸ add_nonneg (add_nonneg (mul_nonneg u0 J0.le) (mul_nonneg v0 (inv_pos.2 a0).le)) (mul_nonneg t0.le (by linarith))
  have l1 : l ≤ 1 := by
    refine sub_nonneg.1 (el ▸ add_nonneg (add_nonneg (mul_nonneg u0 k0.le) ?_) (mul_nonneg t0.le (by linarith)))
    exact mul_nonneg (mul_nonneg v0 m0.le) (inv_pos.2 a0).le
  refine ⟨l, u, t, l0, l1, u0, u1, t0, ?_⟩
  match_scalars
  all_goals first
    | (rw [hl]; ring1)
    | (rw [ht]; field_simp; ring1)
    | linear_combination el

/-- Two rows of the outline `0 5 2 6`, at a view `(1 + ε) p - b e + (m + w) g` with strict signs. -/
theorem rows_apcq (W : Core x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N)
    (hL : ¬ IsLocallyRupert (univ.image x)) (n0 : b * s1 < m) {ε w : ℝ} (ε0 : 0 < ε) (w0 : 0 < w)
    (U4 : 1 + ε - b + (1 - J - c) / k * (m + w) < 0) (V1 : 0 < N * ε + a + w) (V0 : 0 < H * (1 + ε) - s0 * b + (m + w))
    (V4 : (1 - c - k) / J * (1 + ε) - b + (m + w) < 0) :
    0 ≤ ⟪view x (1 + ε) (-b) (m + w), x 5 - x 2⟫ ∧ 0 ≤ ⟪view x (1 + ε) (-b) (m + w), x 6 - x 2⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have c0 := W.c0
  obtain ⟨R1, an, -⟩ := W.values
  have bb : b ≠ 0 := b0.ne'
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  obtain ⟨v, hv⟩ : ∃ v, v = view x (1 + ε) (-b) (m + w) := ⟨_, rfl⟩
  have p0 : 0 < ⟪U 0, v⟫ := by
    rw [hv]; refine view_pos Vl.u0 ?_
    have h1 : 0 < R * (1 + ε) := mul_pos (one_pos.trans R1) (by linarith)
    linarith
  have p1 : 0 < ⟪U 1, v⟫ := by
    rw [hv]; refine view_pos Vl.u1 ?_
    have e : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
    rw [e]
    linarith [mul_pos Vl.G0 w0]
  have p2 : ⟪U 2, v⟫ < 0 := by
    rw [hv]; refine view_neg Vl.u2 ?_
    have e : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
    rw [e]; linarith
  have p4 : ⟪U 4, v⟫ < 0 := hv ▸ view_neg Vl.u4 (by linarith)
  have q0 : 0 < ⟪V 0, v⟫ := hv ▸ view_pos Vl.v0 (by linarith)
  have q1 : 0 < ⟪V 1, v⟫ := by
    rw [hv]; refine view_pos Vl.v1 ?_
    have e : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
    rw [e]; linarith
  have q2 : ⟪V 2, v⟫ < 0 := by
    rw [hv]; refine view_neg Vl.v2 ?_
    rw [neg_div, div_self bb]; linarith
  have q4 : ⟪V 4, v⟫ < 0 := hv ▸ view_neg Vl.v4 (by linarith)
  have ho : HasOutline x v ![0, 5, 2, 6] := by
    refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 1, 6, 5] ![4, 2, 7, 9] (fun j => ?_) (fun j => ?_) (by decide)
    · fin_cases j
      exacts [p0, p1, q1, q0]
    · fin_cases j
      exacts [p4, p2, q2, q4]
  have t1 : 0 < c * (a - 1 - m) + b * (1 - J - k) := by
    have e : c * (a - 1 - m) + b * (1 - J - k) = c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) := by
      linear_combination b * eR
    linarith [W.last]
  have t2 : b * (1 - J - k) ≤ c * m := by
    have e : c * (b * s1) - b * (1 - J - k) = b * (1 - J) * (R - 1) := by linear_combination -b * eR
    have h1 := mul_nonneg (mul_nonneg b0.le (sub_pos.2 W.J1).le) (sub_pos.2 R1).le
    have h2 := mul_le_mul_of_nonneg_left n0.le c0.le
    linarith
  obtain ⟨l, u, t, l0, l1, u0, u1, tp, cr⟩ := cross_apcq (p := x 5 - x 3) (e := x 4 - x 3) (g := x 6 - x 3) a0 b0 m0 J0 c0 k0 ε0.le w0.le t1 t2
  have eC : a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) = x 2 - x 3 := by
    rw [inv_smul_eq_iff₀ a0.ne']
    conv_lhs => rw [W.hm]
    module
  rw [← W.hA, eC] at cr
  have cross : l • x 5 + (1 - l) • x 6 - (u • x 0 + (1 - u) • x 2) = t • v := by
    have e : l • x 5 + (1 - l) • x 6 - (u • x 0 + (1 - u) • x 2) =
        l • (x 5 - x 3) + (1 - l) • (x 6 - x 3) - (u • (x 0 - x 3) + (1 - u) • (x 2 - x 3)) := by module
    rw [e, cr, hv, view]
  have F := quad_front (r := ![0, 5, 2, 6]) (injective Wr) (by decide) ho hL l0 l1 u0 u1 tp cross
  change max ⟪x 0, v⟫ ⟪x 2, v⟫ ≤ min ⟪x 5, v⟫ ⟪x 6, v⟫ at F
  have F2 := (max_le_iff.1 F).2
  rw [← hv]
  exact ⟨SweepThroughAFace.rise (F2.trans (min_le_left _ _)), SweepThroughAFace.rise (F2.trans (min_le_right _ _))⟩

/-- The row at `p - b e + (m + w) g`, where `w = b - m - I`. -/
theorem rows_P (W : Core x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N)
    (hL : ¬ IsLocallyRupert (univ.image x)) (n0 : b * s1 < m) {I w : ℝ} (hI : I * J = 1 - c - k) (hw : w = b - m - I)
    (w0 : 0 ≤ w) (I0 : I < 0) (hS : 0 < H + m - b * s0 + w) (hF : (1 - b) * k + (b - I) * (1 - J - c) < 0) :
    0 ≤ ⟪view x 1 (-b) (m + w), x 5 - x 2⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, -⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have eI : (1 - c - k) / J = I := by rw [← hI, mul_div_cancel_right₀ _ J0.ne']
  have F1 : 1 - b + (1 - J - c) / k * (b - I) < 0 := by
    have e : 1 - b + (1 - J - c) / k * (b - I) = ((1 - b) * k + (b - I) * (1 - J - c)) / k := by field_simp
    rw [e]; exact div_neg_of_neg_of_pos hF k0
  have two : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (1 + ε) (-b) (m + (w + ε * (-I / 2))), x 5 - x 2⟫ := by
    have A1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε - b + (1 - J - c) / k * (m + (w + ε * (-I / 2)))) := by
      refine small (by fun_prop) ?_
      have e : m + w = b - I := by rw [hw]; ring
      simp only [add_zero, zero_mul, e]; linarith
    have A2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * ε + a + (w + ε * (-I / 2)) := by
      refine small (by fun_prop) ?_
      simp only [mul_zero, zero_add, zero_mul, add_zero]; linarith
    have A3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) - s0 * b + (m + (w + ε * (-I / 2))) := by
      refine small (by fun_prop) ?_
      simp only [add_zero, zero_mul, mul_one]; linarith
    filter_upwards [A1, A2, A3, self_mem_nhdsWithin] with ε a1 a2 a3 (ε0 : 0 < ε)
    have εI := mul_pos ε0 (show 0 < -I / 2 by linarith)
    refine (rows_apcq W Vl hL n0 ε0 (by linarith) (by linarith) a2 a3 ?_).1
    have e : I * (1 + ε) - b + (m + (w + ε * (-I / 2))) = -(ε * (-I / 2)) := by rw [hw]; ring
    rw [eI, e]; linarith
  have cont : Continuous fun ε => view x (1 + ε) (-b) (m + (w + ε * (-I / 2))) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have l1 := limit cont two
  simp only [add_zero, zero_mul] at l1
  exact l1

/-- The row at `(1 + λ) p - b e + m g`. -/
theorem rows_four (W : Core x U V a b m i d f J c k s1 R) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N)
    (hL : ¬ IsLocallyRupert (univ.image x)) (n0 : b * s1 < m) {I lam : ℝ} (hI : I * J = 1 - c - k) (w0 : 0 < b - m - I) (I0 : I < 0)
    (hS : 0 ≤ H + m - b * s0) (hF : (1 - b) * k + m * (1 - J - c) < 0) (l0 : 0 ≤ lam) (l1 : (1 + lam - b) * k + m * (1 - J - c) ≤ 0)
    (l2 : 0 ≤ a + N * lam) (l3 : 0 ≤ H + m - b * s0 + H * lam) :
    0 ≤ ⟪view x (1 + lam) (-b) m, x 6 - x 2⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, -⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have eI : (1 - c - k) / J = I := by rw [← hI, mul_div_cancel_right₀ _ J0.ne']
  obtain ⟨F, hFd⟩ : ∃ F, F = (1 - J - c) / k := ⟨_, rfl⟩
  have Fk : F * k = 1 - J - c := by rw [hFd, div_mul_cancel₀ _ k0.ne']
  have neg : ∀ q : ℝ, q * k < 0 → q < 0 := fun q h => by
    by_contra! h'
    exact absurd h (not_lt.2 (mul_nonneg h' k0.le))
  have F1 : 1 - b + F * m < 0 := neg _ (by
    have e : (1 - b + F * m) * k = (1 - b) * k + m * (1 - J - c) := by rw [← Fk]; ring
    rw [e]; exact hF)
  have F2 : 1 + lam - b + F * m ≤ 0 := by
    refine le_of_mul_le_mul_right ?_ k0
    have e : (1 + lam - b + F * m) * k = (1 + lam - b) * k + m * (1 - J - c) := by rw [← Fk]; ring
    rw [e, zero_mul]; exact l1
  -- a strictly interior direction
  obtain ⟨z, z0, z1, z2, z3⟩ : ∃ z, 0 < z ∧ 1 + z - b + F * m + F * ((1 + |H|) * z) < 0 ∧ 0 < a + N * z ∧ (1 + |H|) * z < b - m - I := by
    have A1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < -(1 + z - b + F * m + F * ((1 + |H|) * z)) := by
      refine small (by fun_prop) ?_
      simp only [add_zero, mul_zero]; linarith
    have A2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < a + N * z := small (by fun_prop) (by simpa using a0)
    have A3 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < b - m - I - (1 + |H|) * z := by
      refine small (by fun_prop) ?_
      simp only [mul_zero, sub_zero]; exact w0
    have A0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
    obtain ⟨z, h0, h1, h2, h3⟩ := (A0.and (A1.and (A2.and A3))).exists
    exact ⟨z, h0, by linarith, h2, by linarith⟩
  obtain ⟨η, hη⟩ : ∃ η, η = (1 + |H|) * z := ⟨_, rfl⟩
  rw [← hη] at z1 z3
  have η0 : 0 < η := hη ▸ mul_pos (by positivity) z0
  have Hz : 0 < H * z + η := by
    have h := mul_le_mul_of_nonneg_right (neg_abs_le H) z0.le
    rw [hη]; linarith
  have two : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (1 + ((1 - t) * lam + t * z)) (-b) (m + t * η), x 6 - x 2⟫ := by
    have A1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t := small (by fun_prop) (by norm_num)
    filter_upwards [A1, self_mem_nhdsWithin] with t a1 (t0 : 0 < t)
    have L0 : 0 < (1 - t) * lam + t * z := add_pos_of_nonneg_of_pos (mul_nonneg a1.le l0) (mul_pos t0 z0)
    refine (rows_apcq W Vl hL n0 L0 (mul_pos t0 η0) ?_ ?_ ?_ ?_).2
    · rw [← hFd]
      have h1 := mul_nonpos_of_nonneg_of_nonpos a1.le F2
      have h2 := mul_neg_of_pos_of_neg t0 z1
      linarith
    · have h1 := mul_nonneg a1.le l2
      have h2 := mul_pos t0 (add_pos z2 η0)
      linarith
    · have h1 := mul_nonneg a1.le l3
      have h2 := mul_pos t0 (add_pos_of_nonneg_of_pos hS Hz)
      linarith
    · rw [eI]
      have h1 := mul_nonpos_of_nonpos_of_nonneg I0.le L0.le
      have h2 := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) η0.le
      linarith
  have cont : Continuous fun t => view x (1 + ((1 - t) * lam + t * z)) (-b) (m + t * η) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have h := limit cont two
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h

/-! ### The theorem -/

/-- The theorem for one solid. -/
theorem isLocallyRupert_of_rows (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m) {I ν κ N v1 l pp τ sig lam : ℝ}
    (hI : I * J = 1 - c - k) (I0 : I < 0) (hν : ν * R = m - b * s1) (hκ : κ * b = 1 - c) (w0 : 0 ≤ b - m - I)
    (h3 : R * (b - m) < (m - b * s1) * (-I)) (f1 : J * H + c * s0 + k = 1) (f2 : i * H - d * s0 + f = 1)
    (f3 : i * N - d * v1 + f = 1) (f4 : N - b * v1 + m = a) (hS : 0 < H + m - b * s0 + (b - m - I))
    (hF : (1 - b) * k + (b - I) * (1 - J - c) < 0) (l0 : 0 ≤ l) (l1 : R * l ≤ m - b * s1) (l2 : I * l + b - m ≤ 0)
    (pp0 : 0 ≤ pp) (τ0 : 0 ≤ τ) (sig0 : 0 ≤ sig) (ω0 : 0 ≤ pp + sig - κ)
    (e1 : (a - 1) * pp + l * τ = ν * J + sig * (1 + lam)) (e2 : (1 + l) * τ = (1 + ν) * J - ν * κ - pp - sig)
    (four : sig = 0 ∨ (0 < b - m - I ∧ 0 ≤ H + m - b * s0 ∧ (1 - b) * k + m * (1 - J - c) < 0 ∧ 0 ≤ lam ∧
      (1 + lam - b) * k + m * (1 - J - c) ≤ 0 ∧ 0 ≤ a + N * lam ∧ 0 ≤ H + m - b * s0 + H * lam))
    {c0 cx cD : ℝ} (h0 : c0 = (m - b * s1) * ((1 - J) * R - s1 - pp * (m - b * s1 + (b - m - I)) + sig * (a - (m - b * s1))))
    (hx : cx = pp * (a - 1) * (b - m - I) - ν * ((1 - J) * R - s1 - (m - b * s1) * κ) + sig * a * (1 + lam))
    (hD : cD = pp * (2 * (m - b * s1) + (b - m - I)) - ((1 - J) * R - s1) - (m - b * s1) * κ + sig * (2 * (m - b * s1) - a))
    (E1 : c0 < 0) (E2 : c0 + b * (s0 - s1) * cD < 0) (E3 : c0 + (m - b * s1) / (a - 1) * cx < 0)
    (E4 : c0 + b * (s0 - s1) * cD + (m - b * s1 - b * (s0 - s1)) / (a - 1) * cx < 0) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have J0 : 0 < J := i0.trans W.iJ
  have c0' := W.c0
  have d0 := W.d0
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨R1, an, H', s0', G', N', Vl⟩ := W.values
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  -- the numbers of the faces `016`, `126` are the given ones
  have face : ∀ {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (j : Fin 7), j ∈ t → (6 : Fin 7) ∈ t → ⟪n, x j - x 3⟫ = ⟪n, x 6 - x 3⟫ := by
    intro t n h j hj h6
    have := on h j 6 hj h6
    rw [← sub_sub_sub_cancel_right (x j) (x 6) (x 3), inner_sub_right] at this
    linarith
  have vg : ∀ vp ve vg : ℝ, view x vp ve vg = vp • (x 5 - x 3) + ve • (x 4 - x 3) + vg • (x 6 - x 3) := fun _ _ _ => rfl
  have v6 : x 6 - x 3 = view x 0 0 1 := by rw [vg]; module
  have vA : x 0 - x 3 = view x J c k := by rw [vg]; exact W.hA
  have vB : x 1 - x 3 = view x i (-d) f := by rw [vg, W.hB]; module
  have vC : x 2 - x 3 = view x a⁻¹ (-(b * a⁻¹)) (m * a⁻¹) := by
    have e : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      conv_rhs => rw [W.hm]
      module
    rw [e, vg]; module
  obtain ⟨g1, g2⟩ : J * H' + c * s0' + k = 1 ∧ i * H' - d * s0' + f = 1 := by
    obtain ⟨t, t0, h⟩ := Vl.v0
    have A := face W.b0 0 (by decide) (by decide)
    have B := face W.b0 1 (by decide) (by decide)
    rw [vA, v6, h, h] at A
    rw [vB, v6, h, h] at B
    have A' := mul_left_cancel₀ t0.ne' A
    have B' := mul_left_cancel₀ t0.ne' B
    exact ⟨by linear_combination A', by linear_combination B'⟩
  have g3 : i * N' - d * ((N' + m - a) / b) + f = 1 := by
    obtain ⟨t, t0, h⟩ := Vl.v1
    have B := face W.b1 1 (by decide) (by decide)
    rw [vB, v6, h, h] at B
    have B' := mul_left_cancel₀ t0.ne' B
    linear_combination B'
  have D0 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0' i0)
  have es0 : s0' = s0 := by
    have h : (s0' - s0) * (J * d + c * i) = 0 := by linear_combination i * g1 - i * f1 - J * g2 + J * f2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right D0.ne')
  have eH : H' = H := by
    have h : J * (H' - H) = 0 := by rw [es0] at g1; linear_combination g1 - f1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  have eN : N' = N := by
    have h : (N' - N) * (i * b - d) = 0 := by
      have g : i * b * N' - d * (N' + m - a) + f * b = b := by
        have e := congrArg (fun z => z * b) g3
        simp only [sub_mul, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ bb] at e
        linear_combination e
      linear_combination g - b * f3 + d * f4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (sub_pos.2 di).ne')
  rw [es0, eH, eN] at Vl
  have s1l : s1 < s0 := Vl.ss
  -- the heights
  have v1' : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -W.hR
    have h := add_pos (mul_pos j0 (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  have Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 := ⟨f1, f2, W.es, s10, n0, v1', sub_pos.2 W.K⟩
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have g0 : g ≠ 0 := fun h => Δ (by rw [← hg, h]; simp [det3])
  have G0 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  obtain ⟨u, hu⟩ : ∃ z, z = ⟪p, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨S, hS'⟩ : ∃ z, z = ⟪e, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ z, z = ⟪p, p⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ z, z = ⟪p, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ z, z = ⟪e, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  have pg : ⟪p, g⟫ = u * ⟪g, g⟫ := by rw [hu, div_mul_cancel₀ _ G0.ne']
  have eg : ⟪e, g⟫ = S * ⟪g, g⟫ := by rw [hS', div_mul_cancel₀ _ G0.ne']
  have PP : ⟪p, p⟫ = P * ⟪g, g⟫ := by rw [hP, div_mul_cancel₀ _ G0.ne']
  have PE : ⟪p, e⟫ = pe * ⟪g, g⟫ := by rw [hpe, div_mul_cancel₀ _ G0.ne']
  have EE : ⟪e, e⟫ = ee * ⟪g, g⟫ := by rw [hee, div_mul_cancel₀ _ G0.ne']
  have inner : ∀ α β γ α' β' γ' : ℝ, ⟪view x α β γ, view x α' β' γ'⟫ = ⟪g, g⟫ * gram P pe u ee S α β γ α' β' γ' := by
    intro α β γ α' β' γ'
    rw [vg, vg, ← hp, ← he, ← hg]
    simp only [gram, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, pg, eg, PP, PE, EE]
    ring
  have scale : ∀ t : ℝ, 0 ≤ ⟪g, g⟫ * t → 0 ≤ t := fun t h => nonneg_of_mul_nonneg_right h G0
  obtain ⟨X0, au, -, -, s1S, Ss, -⟩ := ApexEdgeHeights.heights Wr Lb hL (X := u) (Z := a⁻¹ * (u - b * S + m)) (S := S)
    (by rw [← hp, ← hg]; exact pg)
    (by
      rw [show ⟪x 6 - x 3, x 6 - x 3⟫ = ⟪g, g⟫ by rw [hg], vC, v6, inner]
      simp only [gram]; ring)
    (by rw [← he, ← hg]; exact eg)
  -- the rows
  have eC : ∀ w : ℝ³, ∀ q : Fin 7, ∀ α β γ : ℝ, x q - x 2 = a⁻¹ • view x α β γ → 0 ≤ ⟪w, x q - x 2⟫ → 0 ≤ ⟪w, view x α β γ⟫ := by
    intro w q α β γ h r
    rw [h, real_inner_smul_right] at r
    exact nonneg_of_mul_nonneg_right r (inv_pos.2 a0)
  have d5 : x 5 - x 2 = a⁻¹ • view x (a - 1) b (-m) := by
    have s : x 5 - x 2 = (x 5 - x 3) - (x 2 - x 3) := by abel
    have v5 : x 5 - x 3 = view x 1 0 0 := by rw [vg]; module
    rw [s, vC, v5, vg, vg, vg]
    match_scalars <;> field_simp <;> ring
  have d6 : x 6 - x 2 = a⁻¹ • view x (-1) b (a - m) := by
    have s : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := by abel
    rw [s, vC, v6, vg, vg, vg]
    match_scalars <;> field_simp <;> ring
  have rP : 0 ≤ gram P pe u ee S 1 (-b) (m + (b - m - I)) (a - 1) b (-m) := by
    have h := eC _ 5 _ _ _ d5 (rows_P W Vl hL n0 hI rfl w0 I0 hS hF)
    rw [inner] at h
    exact scale _ h
  have nR : R * ν ≤ m - b * s1 := by linarith
  have R0 : 0 < R := one_pos.trans R1
  have ν0 : 0 ≤ ν := nonneg_of_mul_nonneg_left (b := R) (by linarith) R0
  have rS : 0 ≤ gram P pe u ee S ν b (-m) (-J) (1 - c) (-k) := by
    have c2 : I * ν + b - m ≤ 0 := by
      have h : (I * ν + b - m) * R ≤ 0 := by
        have e : (I * ν + b - m) * R = I * (m - b * s1) + (b - m) * R := by rw [← hν]; ring
        rw [e]; linarith
      exact nonpos_of_mul_nonpos_left h R0
    have h := (rows_apde W Vl hL n0 hI w0 hF h3 I0 ν0 nR c2).1
    have v : x 4 - x 0 = view x (-J) (1 - c) (-k) := by
      have s : x 4 - x 0 = (x 4 - x 3) - (x 0 - x 3) := by abel
      rw [s, vA, vg, vg]; module
    rw [v, inner] at h
    exact scale _ h
  have rT : 0 ≤ gram P pe u ee S l b (-m) 1 0 0 := by
    have h := (rows_apde W Vl hL n0 hI w0 hF h3 I0 l0 l1 l2).2
    have v5 : x 5 - x 3 = view x 1 0 0 := by rw [vg]; module
    rw [v5, inner] at h
    exact scale _ h
  have r4 : 0 ≤ sig * gram P pe u ee S (1 + lam) (-b) m (-1) b (a - m) := by
    rcases four with h | ⟨q1, q2, q3, q4, q5, q6, q7⟩
    · rw [h, zero_mul]
    · have h := eC _ 6 _ _ _ d6 (rows_four W Vl hL n0 hI q1 I0 q2 q3 q4 q5 q6 q7)
      rw [inner] at h
      exact mul_nonneg sig0 (scale _ h)
  have sq : 0 ≤ gram P pe u ee S 0 b (-(b * s1)) 0 b (-(b * s1)) := by
    have h := real_inner_self_nonneg (x := view x 0 b (-(b * s1)))
    rw [inner] at h
    exact scale _ h
  have id := identity (P := P) (pe := pe) (x := u) (ee := ee) (eg := S) (W := b - m - I) (a := a) (b := b) (m := m) (J := J) (c := c)
    (k := k) (R := R) (s1 := s1) (ν := ν) (κ := κ) (l := l) (pp := pp) (τ := τ) (sig := sig) (lam := lam)
    (by linarith) (by linarith) (by linarith) e1 e2
  rw [hν, ← h0, ← hx, ← hD] at id
  have pos := add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg pp0 rP) rS) (mul_nonneg τ0 rT)) r4) (mul_nonneg ω0 sq)
  rw [id] at pos
  have neg := neg_quad (β := a - 1) (n := m - b * s1) (d0 := b * (s0 - s1)) (x := u) (D := b * (S - s1)) (c0 := c0) (cx := cx)
    (cD := cD) (by linarith [sub_pos.2 n0]) X0 (mul_nonneg b0.le (sub_nonneg.2 s1S)) (mul_le_mul_of_nonneg_left (by linarith) b0.le)
    (by linarith) E1 E2 E3 E4
  exact absurd neg (not_lt.2 pos)

/-- The theorem for every linear image. -/
theorem linear_of_rows (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m) {I ν κ N v1 l pp τ sig lam : ℝ}
    (hI : I * J = 1 - c - k) (I0 : I < 0) (hν : ν * R = m - b * s1) (hκ : κ * b = 1 - c) (w0 : 0 ≤ b - m - I)
    (h3 : R * (b - m) < (m - b * s1) * (-I)) (f1 : J * H + c * s0 + k = 1) (f2 : i * H - d * s0 + f = 1)
    (f3 : i * N - d * v1 + f = 1) (f4 : N - b * v1 + m = a) (hS : 0 < H + m - b * s0 + (b - m - I))
    (hF : (1 - b) * k + (b - I) * (1 - J - c) < 0) (l0 : 0 ≤ l) (l1 : R * l ≤ m - b * s1) (l2 : I * l + b - m ≤ 0)
    (pp0 : 0 ≤ pp) (τ0 : 0 ≤ τ) (sig0 : 0 ≤ sig) (ω0 : 0 ≤ pp + sig - κ)
    (e1 : (a - 1) * pp + l * τ = ν * J + sig * (1 + lam)) (e2 : (1 + l) * τ = (1 + ν) * J - ν * κ - pp - sig)
    (four : sig = 0 ∨ (0 < b - m - I ∧ 0 ≤ H + m - b * s0 ∧ (1 - b) * k + m * (1 - J - c) < 0 ∧ 0 ≤ lam ∧
      (1 + lam - b) * k + m * (1 - J - c) ≤ 0 ∧ 0 ≤ a + N * lam ∧ 0 ≤ H + m - b * s0 + H * lam))
    {c0 cx cD : ℝ} (h0 : c0 = (m - b * s1) * ((1 - J) * R - s1 - pp * (m - b * s1 + (b - m - I)) + sig * (a - (m - b * s1))))
    (hx : cx = pp * (a - 1) * (b - m - I) - ν * ((1 - J) * R - s1 - (m - b * s1) * κ) + sig * a * (1 + lam))
    (hD : cD = pp * (2 * (m - b * s1) + (b - m - I)) - ((1 - J) * R - s1) - (m - b * s1) * κ + sig * (2 * (m - b * s1) - a))
    (E1 : c0 < 0) (E2 : c0 + b * (s0 - s1) * cD < 0) (E3 : c0 + (m - b * s1) / (a - 1) * cx < 0)
    (E4 : c0 + b * (s0 - s1) * cD + (m - b * s1 - b * (s0 - s1)) / (a - 1) * cx < 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (x j)) :=
  isLocallyRupert_of_rows (x := fun j => A (x j)) (U := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U j))
    (V := fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V j)) { toRing := W.toRing.map A, es := W.es, K := W.K, hR := W.hR, last := W.last }
    s10 n0 hI I0 hν hκ w0 h3 f1 f2 f3 f4 hS hF l0 l1 l2 pp0 τ0 sig0 ω0 e1 e2 four h0 hx hD E1 E2 E3 E4

/-- The four rows without the row of `rows_four`, with explicit weights, for every linear image. -/
theorem linear_of_four_rows (W : Core x U V a b m i d f J c k s1 R) (s10 : 0 < s1) (n0 : b * s1 < m) {I n w ν κ l pp τ : ℝ}
    (hI : I * J = 1 - c - k) (I0 : I < 0) (hn : n = m - b * s1) (hw : w = b - m - I) (hν : ν * R = n) (hκ : κ * b = 1 - c) (w0 : 0 ≤ w)
    (h3 : R * (b - m) < n * (-I)) (f1 : J * H + c * s0 + k = 1) (f2 : i * H - d * s0 + f = 1) (hS : 0 < H + m - b * s0 + w)
    (hF : (1 - b) * k + (b - I) * (1 - J - c) < 0) (hl : l = max 0 ((b - m) / (-I)))
    (hpp : pp * ((a - 1) * (1 + l) - l) = ν * J - l * (J - ν * κ)) (hτ : τ * (1 + l) = (1 + ν) * J - ν * κ - pp)
    (pp0 : 0 ≤ pp) (τ0 : 0 ≤ τ) (ω0 : κ ≤ pp)
    (E1 : (1 - J) * R - s1 < pp * (n + w)) {c0 cx cD : ℝ} (h0 : c0 = n * ((1 - J) * R - s1 - pp * (n + w)))
    (hx : cx = pp * (a - 1) * w - ν * ((1 - J) * R - s1 - n * κ)) (hD : cD = pp * (2 * n + w) - ((1 - J) * R - s1) - n * κ)
    (E2 : c0 + b * (s0 - s1) * cD < 0) (E3 : c0 + n / (a - 1) * cx < 0)
    (E4 : c0 + b * (s0 - s1) * cD + (n - b * (s0 - s1)) / (a - 1) * cx < 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (x j)) := by
  subst hn hw
  obtain ⟨-, b0, -, -, i0, di, -, -⟩ := W.toRing.pos
  have R1 := W.values.1
  have R0 : 0 < R := one_pos.trans R1
  have bb : b ≠ 0 := b0.ne'
  have ib : i * b - d ≠ 0 := (sub_pos.2 di).ne'
  obtain ⟨N, hN⟩ : ∃ N, N = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have eN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hN, div_mul_cancel₀ _ ib]
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = (N + m - a) / b := ⟨_, rfl⟩
  have ev : v1 * b = N + m - a := by rw [hv1, div_mul_cancel₀ _ bb]
  have f3 : i * N - d * v1 + f = 1 := by
    refine mul_right_cancel₀ bb ?_
    linear_combination eN - d * ev
  have f4 : N - b * v1 + m = a := by linear_combination -ev
  have l0 : 0 ≤ l := hl ▸ le_max_left _ _
  have nI : 0 < -I := neg_pos.2 I0
  have l1 : R * l ≤ m - b * s1 := by
    have h : l ≤ (m - b * s1) / R := by
      rw [hl]
      refine max_le (div_nonneg (sub_pos.2 n0).le R0.le) ?_
      rw [div_le_div_iff₀ nI R0]; linarith
    rw [le_div_iff₀ R0] at h; linarith
  have l2 : I * l + b - m ≤ 0 := by
    have h : (b - m) / (-I) ≤ l := hl ▸ le_max_right _ _
    rw [div_le_iff₀ nI] at h; linarith
  have e1 : (a - 1) * pp + l * τ = ν * J + 0 * (1 + 0) := by
    have h : (1 + l) * ((a - 1) * pp + l * τ - ν * J) = 0 := by linear_combination hpp + l * hτ
    have := (mul_eq_zero.1 h).resolve_left (by linarith : (1 + l : ℝ) ≠ 0)
    linarith
  have ν0 : 0 < ν := pos_of_mul_pos_left (b := R) (by linarith) R0.le
  refine linear_of_rows (lam := 0) (sig := 0) (l := l) (pp := pp) (τ := τ) (c0 := c0) (cx := cx) (cD := cD) W s10 n0 hI I0 hν hκ w0 h3 f1 f2
    f3 f4 hS hF l0 l1 l2 pp0 τ0 le_rfl (by linarith) e1 (by linear_combination hτ) (.inl rfl)
    (by rw [h0]; ring) (by rw [hx]; ring) (by rw [hD]; ring) ?_ E2 E3 E4 A
  rw [h0]
  exact mul_neg_of_pos_of_neg (sub_pos.2 n0) (sub_neg.2 E1)

/-! ### An example -/

theorem normal {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, x j⟫ = v) ∧ (j ∉ t → ⟪n, x j⟫ < v)) :
    IsOuterNormal x t n := fun i hi j => by
  rw [(h i).1 hi]; exact h j

/-- The vertices: `p`, `e`, `g` are the unit vectors and `x 3 = 0`. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[1 / 5, 1, 249969 / 312500], !₂[1 / 20, -(1 / 1250), 95000103 / 100000000], !₂[10000 / 19001, -(16000 / 19001), 2813 / 3125 * (10000 / 19001)],
    !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

/-- The solid satisfies the hypotheses of `linear_of_four_rows`. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  have W : Core exX
      ![!₂[1000001 / 1000000, 1 / 10000, 1], !₂[1, (2813 / 3125 * (18990999 / 18991019) + 1 - 19001 / 10000) / (8 / 5), 18990999 / 18991019],
        !₂[0, -(2813 / 3125 / (8 / 5)), -1], !₂[0, 0, -1], !₂[1, 1, (1 - 1 / 5 - 1) / (249969 / 312500)]]
      ![!₂[208996039 / 209000000, 861 / 8360000, 1], !₂[49499 / 49500, 197 / 7920000, 1], !₂[-1, -(5 / 8), 0], !₂[-1, 0, 0],
        !₂[-(249969 / 62500), 1, 1]]
      (19001 / 10000) (8 / 5) (2813 / 3125) (1 / 20) (1 / 1250) (95000103 / 100000000) (1 / 5) 1 (249969 / 312500) (1 / 10000)
      (1000001 / 1000000) :=
    { a0 := by
        refine normal (v := 1000001 / 1000000) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      a1 := by
        refine normal (v := 1) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      a2 := by
        refine normal (v := 0) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      a3 := by
        refine normal (v := 0) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      a4 := by
        refine normal (v := 1) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      b0 := by
        refine normal (v := 1) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      b1 := by
        refine normal (v := 1) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      b2 := by
        refine normal (v := 0) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      b3 := by
        refine normal (v := 0) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      b4 := by
        refine normal (v := 1) fun j => ?_
        fin_cases j <;> norm_num [exX, PiLp.inner_apply, Fin.sum_univ_three]
      hm := by
        ext t; fin_cases t <;> norm_num [exX]
      hA := by
        ext t; fin_cases t <;> norm_num [exX]
      hB := by
        ext t; fin_cases t <;> norm_num [exX]
      c0 := by norm_num
      d0 := by norm_num
      iJ := by norm_num
      J1 := by norm_num
      es := by norm_num
      K := by norm_num
      hR := by norm_num
      last := by norm_num }
  have el : max (0 : ℝ) ((8 / 5 - 2813 / 3125) / (-(-(249969 / 62500)))) = 14580 / 83323 := by
    rw [max_eq_right] <;> norm_num
  refine linear_of_four_rows (I := -(249969 / 62500)) (H := 208996039 / 209000000) (s0 := 861 / 8360000) (n := 9 / 10)
    (w := 293709 / 62500) (ν := 900000 / 1000001) (κ := 0) (l := 14580 / 83323) (pp := 120821370840000 / 735425638424903)
    (τ := 675075363690323 / 3677128192124515) W (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) el.symm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) (by norm_num)
    (by norm_num) A

end FourRows

end MinimalityExtra
