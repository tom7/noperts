module

public import MinimalityExtra.TwoWrongSignsShears
public import MinimalityExtra.TwoCutsFromAnAltitude

/-!
# Two wrong signs for the type of the Septopert: the third case of the shear and the second corner

The notation is as in the file on the two shears: `I, J, K = p i, p j, p k`, `X, Y = x (3 + i), x (3 + j)`, all relative to the tip, and `V = X - J`.

- `vertex_product_pos`: `⟪I, V⟫ > 0`, so `⟪X, V⟫ ≤ 0` implies `⟪X - I, V⟫ < 0`.
- `shear`: the four cases of the shear at `j k`.
- `second_shear_and_second_corner`: `⟪X - I, V⟫ ≤ 0` and `⟪X - Y, X - K⟫ ≤ 0` contradict the angles at the tip, one view through two piercing points
  and one row from an altitude. No guard of a shear is used.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoShears

open TipPiercing Below AcuteBase OneWrongSign

/-! ## The signs -/

/-- If the face with the vertex `X` has the normal `(a, 1, -b)` with `b ≥ 0`, the face of the other vertex is above `Y`, and the line to `Y` pierces on the inner side,
then `y₁ (1 - x₂) < x₁ (1 - y₂)`. -/
theorem sign_chord {x1 x2 x3 y1 y2 y3 a b : ℝ} (x10 : 0 < x1) (x21 : x2 < 1) (x30 : 0 ≤ x3) (b0 : 0 ≤ b) (P0 : 0 < x2 + x3 - 1)
    (D : x1 * (y2 + y3 - 1) < y1 * (x2 + x3 - 1)) (on : a * x1 + x2 - b * x3 = 1) (under : a * y1 + y2 - b * y3 < 1) :
    y1 * (1 - x2) < x1 * (1 - y2) := by
  have u0 : 0 < 1 - x2 := sub_pos.2 x21
  have e1 : a * x1 = 1 - x2 + b * x3 := by linear_combination on
  have a0 : 0 < a := pos_of_mul_pos_left (e1 ▸ add_pos_of_pos_of_nonneg u0 (mul_nonneg b0 x30)) x10.le
  have u1 : a * y1 < 1 - y2 + b * y3 := by linarith only [under]
  have h4 : 0 < (1 + b) * (x3 * (1 - y2) - y3 * (1 - x2)) := by
    have k1 := mul_lt_mul_of_pos_left u1 P0
    have k2 := mul_lt_mul_of_pos_left D a0
    have k3 : (x2 + x3 - 1) * (1 - y2 + b * y3) - a * x1 * (y2 + y3 - 1) = (1 + b) * (x3 * (1 - y2) - y3 * (1 - x2)) := by rw [e1]; ring
    linear_combination k1 + k2 + k3
  have F4 := pos_of_mul_pos_right h4 (by linarith only [b0])
  have h2 : 0 < a * (x1 * (1 - y2) - y1 * (1 - x2)) := by
    have k1 := mul_lt_mul_of_pos_left u1 u0
    have k2 : a * x1 * (1 - y2) = (1 - x2 + b * x3) * (1 - y2) := by rw [e1]
    have k3 := mul_nonneg b0 F4.le
    linear_combination k1 - k2 + k3
  exact sub_pos.1 (pos_of_mul_pos_right h2 a0.le)

/-- The multiplier of the second corner against the altitude row is positive. Here `t = R_j / R_i`. -/
theorem sign_main {x1 x2 y1 y2 t : ℝ} (x10 : 0 < x1) (x11 : x1 < 1) (x20 : 0 < x2) (x21 : x2 < 1) (y11 : y1 < 1) (y20 : 0 < y2) (t0 : 0 < t)
    (D : x1 * t < y1) (D' : y2 < x2 * t) (de : 0 < x2 - y2) (F : y1 * (1 - x2) < x1 * (1 - y2)) :
    0 < (1 - x2) * ((x2 - y2) - x2 * (y1 - x1 * t)) + y2 / t * ((1 - x1) * (1 - y2) - (1 - y1) * (1 - x2)) := by
  have u0 : 0 < 1 - x2 := sub_pos.2 x21
  obtain ⟨p, hp⟩ : ∃ p, p = x2 * t - y2 := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact sub_pos.2 D'
  have pA : x1 * p < x2 * y1 - x1 * y2 := by
    rw [hp]; linear_combination mul_lt_mul_of_pos_left D x20
  have key : 0 < y2 * (1 - x1) * (x2 - y2) - (1 - x2) * (y2 * (1 - x1) - x2 * (1 - y1) - x1 * y2) * p + (1 - x2) * x1 * p ^ 2 := by
    have q0 := mul_pos (mul_pos y20 (sub_pos.2 x11)) de
    have sq := mul_nonneg (mul_nonneg u0.le x10.le) (sq_nonneg p)
    rcases le_or_gt (y2 * (1 - x1) - x2 * (1 - y1) - x1 * y2) 0 with h | h
    · have := mul_nonneg (mul_nonneg u0.le p0.le) (neg_nonneg.2 h)
      linear_combination q0 + sq + this
    · have up : (1 - x2) * p < x2 - y2 := by
        have k1 := mul_lt_mul_of_pos_left pA u0
        have k2 := mul_lt_mul_of_pos_left F x20
        refine lt_of_mul_lt_mul_left ?_ x10.le
        linear_combination k1 + k2
      have lt : y2 * (1 - x1) - x2 * (1 - y1) - x1 * y2 < y2 * (1 - x1) := by
        have := mul_pos x20 (sub_pos.2 y11)
        linarith only [this, mul_pos x10 y20]
      have := mul_lt_mul'' up lt (mul_nonneg u0.le p0.le) h.le
      linear_combination this + sq
  have e : ((1 - x2) * ((x2 - y2) - x2 * (y1 - x1 * t)) + y2 / t * ((1 - x1) * (1 - y2) - (1 - y1) * (1 - x2))) * (x2 * t)
      = y2 * (1 - x1) * (x2 - y2) - (1 - x2) * (y2 * (1 - x1) - x2 * (1 - y1) - x1 * y2) * p + (1 - x2) * x1 * p ^ 2 := by
    rw [hp]; field_simp; ring
  exact pos_of_mul_pos_left (e ▸ key) (mul_pos x20 t0).le

/-! ## The vector inequalities -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟪I, X - J⟫ > 0`, from the row `⟪K + Γ I, I⟫ ≥ 0` of an altitude. -/
theorem vertex_product_inequality (I J K : E) (x1 x2 x3 Γ : ℝ) (x21 : x2 < 1) (x30 : 0 ≤ x3) (eΓ : Γ * x3 = x1 + x2 - 1) (I0 : I ≠ 0) (IJ : ⟪I, J⟫ ≤ 0)
    (L : 0 ≤ ⟪K + Γ • I, I⟫) : 0 < ⟪I, (x1 • I + x2 • J + x3 • K) - J⟫ := by
  have e : ⟪I, (x1 • I + x2 • J + x3 • K) - J⟫ = x3 * ⟪K + Γ • I, I⟫ + (1 - x2) * (⟪I, I⟫ - ⟪I, J⟫) := by
    simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I K]
    linear_combination (-⟪I, I⟫) * eΓ
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg x30 L) (mul_pos (sub_pos.2 x21) (sub_pos.2 (IJ.trans_lt (real_inner_self_pos.2 I0))))

/-- **The second shear case against the second corner.** `D` and `D'` say that the two lines pierce on the inner sides; `(a, 1, -b)` and `(1, a', -b')` are the
normals of the two faces; `PV` is the view through two piercing points and `R1` the row of an altitude. -/
theorem second_shear_inequality (I J K : E) (x1 x2 x3 y1 y2 y3 a b a' b' ci cj s Γ : ℝ)
    (x10 : 0 < x1) (x20 : 0 < x2) (x21 : x2 < 1) (x30 : 0 ≤ x3) (x31 : x3 < 1) (y11 : y1 < 1) (y20 : 0 < y2) (y30 : 0 ≤ y3)
    (Ri : 0 < x1 + x2 + x3 - 1) (Rj : 0 < y1 + y2 + y3 - 1) (P0 : 0 < x2 + x3 - 1) (P0' : 0 < y1 + y3 - 1)
    (D : x1 * (y1 + y2 + y3 - 1) < y1 * (x1 + x2 + x3 - 1)) (D' : y2 * (x1 + x2 + x3 - 1) < x2 * (y1 + y2 + y3 - 1))
    (b0 : 0 ≤ b) (on : a * x1 + x2 - b * x3 = 1) (under : a * y1 + y2 - b * y3 < 1)
    (b0' : 0 ≤ b') (on' : y1 + a' * y2 - b' * y3 = 1) (under' : x1 + a' * x2 - b' * x3 < 1)
    (ei : ci * (x1 + x2 + x3 - 1) = x1) (ej : cj * (y1 + y2 + y3 - 1) = y2) (es : s * (x2 + x3 - 1) = x1) (eΓ : Γ * x2 = x1 + x3 - 1)
    (K0 : K ≠ 0) (IK : ⟪I, K⟫ ≤ 0) (JK : ⟪J, K⟫ ≤ 0) (X Y : E) (hX : X = x1 • I + x2 • J + x3 • K) (hY : Y = y1 • I + y2 • J + y3 • K)
    (S : ⟪X - I, X - J⟫ ≤ 0) (C : ⟪X - Y, X - K⟫ ≤ 0) (PV : 0 ≤ ⟪K - I, ci • I + cj • J + (1 - ci - cj) • K⟫)
    (R1 : 0 ≤ ⟪J + Γ • K, K + s • I⟫) : False := by
  have u0 : 0 < 1 - x2 := sub_pos.2 x21
  have F2 : y1 * (1 - x2) < x1 * (1 - y2) := by
    refine sign_chord x10 x21 x30 b0 P0 ?_ on under
    linear_combination D
  have Fm : x2 * (1 - y1) < y2 * (1 - x1) := by
    refine sign_chord (a := a') (b := b') (x3 := y3) (y3 := x3) y20 y11 y30 b0' (by linarith only [P0']) ?_
      (by linear_combination on') (by linear_combination under')
    linear_combination D'
  have x11 : x1 < 1 := by
    have h := pos_of_mul_pos_right ((mul_pos x20 (sub_pos.2 y11)).trans Fm) y20.le
    exact sub_pos.1 h
  obtain ⟨t, ht⟩ : ∃ t, t = (y1 + y2 + y3 - 1) / (x1 + x2 + x3 - 1) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos Rj Ri
  have Dt : x1 * t < y1 := by rw [ht, ← mul_div_assoc, div_lt_iff₀ Ri]; exact D
  have Dt' : y2 < x2 * t := by rw [ht, ← mul_div_assoc, lt_div_iff₀ Ri]; exact D'
  have A0 : x1 * y2 < x2 * y1 := by
    have k1 := mul_lt_mul_of_pos_left Dt' x10
    have k2 := mul_lt_mul_of_pos_left Dt x20
    linear_combination k1 + k2
  have de : 0 < x2 - y2 := by
    refine pos_of_mul_pos_right (a := x1) ?_ x10.le
    have k1 := mul_pos u0 (sub_pos.2 A0)
    have k2 := mul_pos x20 (sub_pos.2 F2)
    linear_combination k1 + k2
  have E0 : 0 < (1 - x1) * (1 - y2) - (1 - y1) * (1 - x2) := by
    refine pos_of_mul_pos_right (a := x2) ?_ x20.le
    have k1 := mul_pos u0 (sub_pos.2 Fm)
    have k2 := mul_pos (sub_pos.2 x11) de
    linear_combination k1 + k2
  have s0 : 0 < s := pos_of_mul_pos_left (es.symm ▸ x10) P0.le
  have cj0 : 0 < cj := pos_of_mul_pos_left (ej.symm ▸ y20) Rj.le
  have M0 := sign_main x10 x11 x20 x21 y11 y20 t0 Dt Dt' de F2
  -- the multipliers
  obtain ⟨mP, hmP⟩ : ∃ m, m = (x1 + x2 + x3 - 1) * ((1 - x1) * (1 - y2) - (1 - y1) * (1 - x2)) := ⟨_, rfl⟩
  obtain ⟨mR, hmR⟩ : ∃ m, m = (x2 * (x1 * (1 - y2) - y1 * (1 - x2)) + (1 - x2) * (x2 - y2)
      + cj * (x1 + x2 + x3 - 1) * ((1 - x1) * (1 - y2) - (1 - y1) * (1 - x2))) / s := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (x1 + x2 + x3 - 1) * ((1 - x2) * ((x2 - y2) - x2 * (y1 - x1 * t))
      + y2 / t * ((1 - x1) * (1 - y2) - (1 - y1) * (1 - x2))) := ⟨_, rfl⟩
  have mP0 : 0 ≤ mP := hmP ▸ (mul_pos Ri E0).le
  have mR0 : 0 ≤ mR := hmR ▸ (div_pos (add_pos (add_pos (mul_pos x20 (sub_pos.2 F2)) (mul_pos u0 de)) (mul_pos (mul_pos cj0 Ri) E0)) s0).le
  have Mp : 0 < M := hM ▸ mul_pos Ri M0
  have identity : (x2 - y2) * ⟪X - I, X - J⟫ + (1 - x2) * ⟪X - Y, X - K⟫ - mP * ⟪K - I, ci • I + cj • J + (1 - ci - cj) • K⟫
      - mR * ⟪J + Γ • K, K + s • I⟫ = M / (x1 * x2) * ((1 - x3) * ⟪K, K⟫ - x1 * ⟪I, K⟫ - x2 * ⟪J, K⟫) := by
    have eci : ci = x1 / (x1 + x2 + x3 - 1) := by rw [eq_div_iff Ri.ne']; exact ei
    have ecj : cj = y2 / (y1 + y2 + y3 - 1) := by rw [eq_div_iff Rj.ne']; exact ej
    have es' : s = x1 / (x2 + x3 - 1) := by rw [eq_div_iff P0.ne']; exact es
    have eΓ' : Γ = (x1 + x3 - 1) / x2 := by rw [eq_div_iff x20.ne']; exact eΓ
    subst hX hY
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I J, real_inner_comm I K, real_inner_comm J K, hmP, hmR, hM, ht, eci, ecj, es', eΓ']
    have h1 := Ri.ne'
    have h2 := Rj.ne'
    have h3 := P0.ne'
    have h4 := x10.ne'
    have h5 := x20.ne'
    field_simp
    ring
  have rhs : 0 < M / (x1 * x2) * ((1 - x3) * ⟪K, K⟫ - x1 * ⟪I, K⟫ - x2 * ⟪J, K⟫) := by
    refine mul_pos (div_pos Mp (mul_pos x10 x20)) ?_
    have k1 := mul_pos (sub_pos.2 x31) (real_inner_self_pos.2 K0)
    have k2 := mul_nonpos_of_nonneg_of_nonpos x10.le IK
    have k3 := mul_nonpos_of_nonneg_of_nonpos x20.le JK
    linarith only [k1, k2, k3]
  have t1 := mul_nonpos_of_nonneg_of_nonpos de.le S
  have t2 := mul_nonpos_of_nonneg_of_nonpos u0.le C
  have t3 := mul_nonneg mP0 PV
  have t4 := mul_nonneg mR0 R1
  linarith only [identity, rhs, t1, t2, t3, t4]

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

theorem Normals.acute (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (a d : Fin 3) (h : a ≠ d) : ⟪P x a, P x d⟫ ≤ 0 := by
  obtain ⟨m, hm⟩ := S.faces {3, 4, 5} (by decide)
  obtain ⟨t', f', g', H'⟩ := exists_solid (nine_of_ten S.faces) S.coord
  obtain ⟨h1, h2, h3⟩ := H'.no_acute hm S.below hN
  unfold P
  fin_cases a <;> fin_cases d <;> first
  | exact absurd rfl h
  | exact h1
  | exact h2
  | exact h3
  | exact (real_inner_comm _ _).trans_le h1
  | exact (real_inner_comm _ _).trans_le h2
  | exact (real_inner_comm _ _).trans_le h3

theorem Normals.edge_ne (S : Normals x q G) (a : Fin 3) : P x a ≠ 0 := fun h => by
  have := S.one a
  rw [h, inner_zero_right] at this
  exact zero_ne_one this

/-- The equation of the face with `X` in the basis of the edges, and the sign of the other vertex. -/
theorem Normals.face_row (S : Normals x q G) (a d e : Fin 3) (had : a ≠ d) (hde : d ≠ e) (hae : a ≠ e) :
    ⟪G d, P x a⟫ * q a a + q a d + ⟪G d, P x e⟫ * q a e = 1 ∧ ⟪G d, P x a⟫ * q d a + q d d + ⟪G d, P x e⟫ * q d e < 1 := by
  have N := S.nums
  have h1 := N.face d a had.symm
  have h2 := N.opposite d
  rw [sum_three' _ had hde hae] at h1 h2
  simp only [N.diag] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **The product of the edge to `x i` with `X - x j` is positive.** -/
theorem vertex_product_pos (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ji : 0 ≤ ⟪G j, P x i⟫) : 0 < ⟪P x i, Q x i - P x j⟫ := by
  have N := S.nums
  have eR : ∑ m, q i m - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := N.height i
  have Rj := N.height j
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = (q i i + q i j - 1) / q i k := ⟨_, rfl⟩
  have eΓ : Γ * q i k = q i i + q i j - 1 := by rw [hΓ, div_mul_cancel₀ _ (N.pos i k).ne']
  have cuts : ∀ B : ℝ, 0 ≤ B → 1 - q j j / (∑ m, q j m - 1) ≤ B * (q j j / (∑ m, q j m - 1)) →
      -⟪P x j, P x k⟫ + Γ * -⟪P x i, P x j⟫ ≤ B * (Γ * ⟪P x i, P x i⟫ - -⟪P x i, P x k⟫) := fun B B0 hB =>
    (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN i j k hij hjk hik (P x) (fun _ => rfl)
      (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (G i) (G j) (S.normal i) (S.normal j) Γ (.inl ⟨ji, eΓ.ge⟩)
      0 B (.inl (by rw [zero_mul]; exact (div_pos (N.pos i i) Ri).le)) B0 (.inl hB)).2
  have cj0 : 0 < q j j / (∑ m, q j m - 1) := div_pos (N.pos j j) Rj
  have L : 0 ≤ ⟪P x k + Γ • P x i, P x i⟫ := by
    by_contra! h
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (P x i) (P x k)] at h
    obtain ⟨c, hc⟩ : ∃ c, c = -(⟪P x i, P x k⟫ + Γ * ⟪P x i, P x i⟫) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; linarith only [h]
    obtain ⟨W, hW⟩ : ∃ W, W = -⟪P x j, P x k⟫ + Γ * -⟪P x i, P x j⟫ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = max (max 0 ((1 - q j j / (∑ m, q j m - 1)) / (q j j / (∑ m, q j m - 1)))) ((1 - W) / c) := ⟨_, rfl⟩
    have B0 : 0 ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_left _ _)
    have B1 : (1 - q j j / (∑ m, q j m - 1)) / (q j j / (∑ m, q j m - 1)) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_left _ _)
    have B2 : (1 - W) / c ≤ B := hB ▸ le_max_right _ _
    rw [div_le_iff₀ cj0] at B1
    rw [div_le_iff₀ c0] at B2
    have k1 := cuts B B0 B1
    have e : Γ * ⟪P x i, P x i⟫ - -⟪P x i, P x k⟫ = -c := by rw [hc]; ring
    rw [e, ← hW] at k1
    linarith only [k1, B2]
  have h := vertex_product_inequality (P x i) (P x j) (P x k) (q i i) (q i j) (q i k) Γ (S.below i j hij) (N.pos i k).le eΓ (S.edge_ne i)
    (S.acute hN i j hij) L
  rwa [← Q_expand S i hij hjk hik] at h

/-- **The second case of the shear at `j k` and the second corner at `i k` contradict each other.** The wrong signs may be zero, and no guard is used. -/
theorem second_shear_and_second_corner (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ik : ⟪G i, P x k⟫ ≤ 0) (jk : ⟪G j, P x k⟫ ≤ 0) (ki : 0 ≤ ⟪G k, P x i⟫)
    (s : ⟪Q x i - P x i, Q x i - P x j⟫ ≤ 0) (C : ⟪Q x i - Q x j, Q x i - P x k⟫ ≤ 0) : False := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have eRi : ∑ m, q i m - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ m, q j m - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := N.height i
  have Rj := N.height j
  have cpos : ∀ l, 0 < q l l / (∑ m, q l m - 1) := fun l => div_pos (N.pos l l) (N.height l)
  have c1 : ∀ a d : Fin 3, a ≠ d → q a a / (∑ m, q a m - 1) < 1 := fun a d h => by
    have hs := H.sum_le hN
    have all : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1 := by simpa only [Fin.sum_univ_three] using hs
    have two : q a a / (∑ m, q a m - 1) + q d d / (∑ m, q d m - 1) ≤ ∑ l, q l l / (∑ m, q l m - 1) := by
      rw [← Finset.sum_pair (f := fun l => q l l / (∑ m, q l m - 1)) h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => (cpos l).le
    linarith only [all, two, cpos d]
  have Pi : 0 < q i j + q i k - 1 := by
    have h := c1 i j hij
    rw [div_lt_one Ri, eRi] at h
    linarith only [h]
  have Pj : 0 < q j i + q j k - 1 := by
    have h := c1 j i hij.symm
    rw [div_lt_one Rj, eRj] at h
    linarith only [h]
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun l => q l l / (∑ m, q l m - 1) := ⟨_, rfl⟩
  have ci : c i = q i i / (∑ m, q i m - 1) := by rw [hc]
  have cj : c j = q j j / (∑ m, q j m - 1) := by rw [hc]
  have view := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) (fun l => by rw [hc]) S.below hN i j k hij hjk hik _ rfl
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = q i i / (q i j + q i k - 1) := ⟨_, rfl⟩
  have es : sl * (q i j + q i k - 1) = q i i := by rw [hsl, div_mul_cancel₀ _ Pi.ne']
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = (q i i + q i k - 1) / q i j := ⟨_, rfl⟩
  have eΓ : Γ * q i j = q i i + q i k - 1 := by rw [hΓ, div_mul_cancel₀ _ (N.pos i j).ne']
  have cj0 : 0 < q k k / (∑ m, q k m - 1) := cpos k
  have R1 := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN i k j hik hjk.symm hij (P x) (fun _ => rfl)
      (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (G i) (G k) (S.normal i) (S.normal k) Γ (.inl ⟨ki, eΓ.ge⟩)
      sl ((1 - q k k / (∑ m, q k m - 1)) / (q k k / (∑ m, q k m - 1)))
      (.inl (le_of_eq (by
        have h := Ri.ne'
        have h' := Pi.ne'
        rw [eRi] at h ⊢
        rw [hsl]; field_simp; ring)))
      (div_nonneg (sub_nonneg.2 (c1 k i hik.symm).le) cj0.le) (.inl (div_mul_cancel₀ _ cj0.ne').ge)).1
  obtain ⟨fi, fi'⟩ := S.face_row i j k hij hjk hik
  obtain ⟨fj, fj'⟩ := S.face_row j i k hij.symm hik hjk
  refine second_shear_inequality (P x i) (P x j) (P x k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) ⟪G j, P x i⟫ (-⟪G j, P x k⟫)
    ⟪G i, P x j⟫ (-⟪G i, P x k⟫) (c i) (c j) sl Γ (N.pos i i) (N.pos i j) (S.below i j hij) (N.pos i k).le
    (S.below i k hik) (S.below j i hij.symm) (N.pos j j) (N.pos j k).le (eRi ▸ Ri) (eRj ▸ Rj) Pi Pj
    (by rw [← eRi, ← eRj]; exact N.pierce i j hij) (by rw [← eRi, ← eRj]; exact N.pierce j i hij.symm)
    (neg_nonneg.2 jk) (by linear_combination fi) (by linear_combination fi')
    (neg_nonneg.2 ik) (by linear_combination fj) (by linear_combination fj')
    (by rw [ci, ← eRi, div_mul_cancel₀ _ Ri.ne']) (by rw [cj, ← eRj, div_mul_cancel₀ _ Rj.ne']) es eΓ (S.edge_ne k)
    (S.acute hN i k hik) (S.acute hN j k hjk) _ _ (Q_expand S i hij hjk hik) (Q_expand S j hij hjk hik) s C ?_ ?_
  · rw [inner_sub_left, sub_nonneg]
    exact view
  · have e : ⟪P x j + Γ • P x k, P x k + sl • P x i⟫
        = ⟪P x k, P x j⟫ + Γ * ⟪P x k, P x k⟫ + sl * ⟪P x i, P x j⟫ + sl * Γ * ⟪P x i, P x k⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (P x j) (P x k), real_inner_comm (P x j) (P x i), real_inner_comm (P x k) (P x i)]
      ring
    rw [e]
    linear_combination R1

/-- The four cases of the shear at `j k`, with `V = X - J`. -/
theorem shear (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (ji : 0 ≤ ⟪G j, P x i⟫)
    (jk : ⟪G j, P x k⟫ < 0) (guard : 0 < ⟪G i, Q x i - P x j⟫) :
    ⟪P x k - Q x i, Q x i - P x j⟫ ≤ 0 ∨ ⟪Q x i, Q x i - P x j⟫ ≤ 0 ∨ ⟪Q x i - P x i, Q x i - P x j⟫ ≤ 0 ∨ ⟪Q x i - Q x k, Q x i - P x j⟫ ≤ 0 := by
  have two : 1 ≤ q i i + q i j := by
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below i j k hij hjk hik (not_le.1 s) (G j) (S.normal j) (.inl ji))
  by_contra! h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [inner_sub_left, sub_pos] at h1 h3 h4
  simp only [P, Q] at jk guard h1 h2 h3 h4
  rw [sub_sub_sub_cancel_right] at guard h1 h2 h3 h4
  exact hN (shearInThePentagonForOneWrongSign x q (nine_of_ten S.faces) S.coord k i j hik.symm hij hjk.symm (S.below k j hjk.symm) (S.below i j hij) two
    (G i) (G j) (S.normal i) (S.normal j) jk _ rfl guard h1 h2 h3 h4)

/-! ## The statement -/

/-- Normals of the three faces with one vertex next to the tip, scaled to the product one with the edge at the tip. -/
theorem exists_three_normals {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} (hF : Faces x) (hq : ∀ i, Q x i = ∑ j, q i j • P x j) (below : ∀ i l, i ≠ l → q i l < 1) (n : Fin 3 → ℝ³)
    (hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l)) :
    ∃ G : Fin 3 → ℝ³, Normals x q G ∧ ∀ l, 0 < ⟪n l, P x l⟫ ∧ G l = (⟪n l, P x l⟫)⁻¹ • n l := by
  have pos := fun l => product_pos l (hn l)
  refine ⟨fun l => (⟪n l, P x l⟫)⁻¹ • n l, ⟨hF, hq, below, fun l => scaled (hn l) (inv_pos.2 (pos l)), fun l => ?_⟩, fun l => ⟨pos l, rfl⟩⟩
  rw [real_inner_smul_left, inv_mul_cancel₀ (pos l).ne']

/-- The same for normals of the faces at `i`, `j`, `k` given one by one, with the signs of their products. -/
theorem exists_normals_at {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} (hF : Faces x) (hq : ∀ i, Q x i = ∑ j, q i j • P x j) (below : ∀ i l, i ≠ l → q i l < 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {g h k' : ℝ³} (hg : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) g)
    (hh : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) h) (hk : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) k') :
    ∃ G : Fin 3 → ℝ³, Normals x q G ∧ (∀ v, ⟪g, v⟫ ≤ 0 → ⟪G i, v⟫ ≤ 0) ∧ (∀ v, ⟪h, v⟫ ≤ 0 → ⟪G j, v⟫ ≤ 0) ∧
      (∀ v, 0 ≤ ⟪h, v⟫ → 0 ≤ ⟪G j, v⟫) ∧ (∀ v, 0 ≤ ⟪k', v⟫ → 0 ≤ ⟪G k, v⟫) := by
  obtain ⟨n, ni, nj, nk⟩ : ∃ n : Fin 3 → ℝ³, n i = g ∧ n j = h ∧ n k = k' :=
    ⟨fun l => if l = i then g else if l = j then h else k', ite_eq_left rfl, by simp only [ite_eq_right hij.symm, ite_eq_left], by simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm]⟩
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  have hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    rcases all l with e | e | e <;> rw [e]
    exacts [ni.symm ▸ hg, nj.symm ▸ hh, nk.symm ▸ hk]
  obtain ⟨G, S, e⟩ := exists_three_normals hF hq below n hn
  have le : ∀ l v, ⟪n l, v⟫ ≤ 0 → ⟪G l, v⟫ ≤ 0 := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (e l).1.le) s
  have ge : ∀ l v, 0 ≤ ⟪n l, v⟫ → 0 ≤ ⟪G l, v⟫ := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonneg (inv_nonneg.2 (e l).1.le) s
  exact ⟨G, S, fun v s => le i v (ni.symm ▸ s), fun v s => le j v (nj.symm ▸ s), fun v s => ge j v (nj.symm ▸ s), fun v s => ge k v (nk.symm ▸ s)⟩

/-- `x (3 + a) - x c` from the tip. -/
theorem Q_sub_P (x : Fin 7 → ℝ³) (a c : Fin 3) : Q x a - P x c = ![x 3, x 4, x 5] a - ![x 0, x 1, x 2] c := by
  unfold Q P; exact sub_sub_sub_cancel_right _ _ _

theorem Q_sub_Q (x : Fin 7 → ℝ³) (a c : Fin 3) : Q x a - Q x c = ![x 3, x 4, x 5] a - ![x 3, x 4, x 5] c := by
  unfold Q; exact sub_sub_sub_cancel_right _ _ _

theorem _root_.MinimalityExtra.locallyRupertForTwoWrongSignsALowVertexAndASecondCorner : LocallyRupertForTwoWrongSignsALowVertexAndASecondCorner := by
  intro x q hF hq below i j k hij hjk hik g h k' hg hh hk gk hk' ki s C
  by_contra hN
  obtain ⟨G, S, lei, lej, -, gek⟩ := exists_normals_at hF hq below hij hjk hik hg hh hk
  exact second_shear_and_second_corner S hN hij hjk hik (lei _ gk) (lej _ hk') (gek _ ki) (by rw [Q_sub_P, Q_sub_P]; exact s) (by rw [Q_sub_Q, Q_sub_P]; exact C)

/-! ## Instances of the hypotheses -/

/-- The numbers of `second_shear_inequality` for the rows `(197, 952, 933) / 1000` and `(998, 407, 841) / 1000`, with `b = b' = 0`. -/
example : (197 / 1000 : ℝ) * (998 / 1000 + 407 / 1000 + 841 / 1000 - 1) < 998 / 1000 * (197 / 1000 + 952 / 1000 + 933 / 1000 - 1) ∧
    (407 / 1000 : ℝ) * (197 / 1000 + 952 / 1000 + 933 / 1000 - 1) < 952 / 1000 * (998 / 1000 + 407 / 1000 + 841 / 1000 - 1) ∧
    (48 / 197 : ℝ) * (197 / 1000) + 952 / 1000 - 0 * (933 / 1000) = 1 ∧ (48 / 197 : ℝ) * (998 / 1000) + 407 / 1000 - 0 * (841 / 1000) < 1 ∧
    (998 / 1000 : ℝ) + 2 / 407 * (407 / 1000) - 0 * (841 / 1000) = 1 ∧ (197 / 1000 : ℝ) + 2 / 407 * (952 / 1000) - 0 * (933 / 1000) < 1 := by
  norm_num

end MinimalityExtra.TwoShears
