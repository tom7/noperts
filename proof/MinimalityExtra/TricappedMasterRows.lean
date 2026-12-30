module

public import MinimalityExtra.TricappedChordRow

@[expose] public section

/-!
# Linear rows for a tetrahedron with three caps which is not locally Rupert

`l`, `m`, `w` are the edges from the hub to the corners `1`, `2`, `3`, `e = m - w`, and `v = l - s m - (1 - s) w`. The letters are
`A = v·v`, `B = v·w`, `S = -v·e`, `β = -w·e`, `T = w·w`, all divided by `e·e`. These are the coordinates of `Flat` with the values
`A - S²`, `B - S β`, `T - β²`, `s - S`, `β`.

* `masterRows`: the linear rows that hold if the solid is not locally Rupert.
* `masterFour`, `boundG`, `boundJ`, `boundA`, `boundX`: bounds for the letters which follow from these rows.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval
open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A B S β T : ℝ}

/-! ### The letters -/

noncomputable def Letters.dlt (L : Letters) : ℝ := 1 / L.d1
noncomputable def Letters.zet (L : Letters) : ℝ := L.s + L.q - 1
noncomputable def Letters.gap (L : Letters) : ℝ := L.p - L.s
noncomputable def Letters.gee (L : Letters) : ℝ := L.s / L.d2
noncomputable def Letters.tau (L : Letters) : ℝ := L.t / L.d3
noncomputable def Letters.sk (L : Letters) : ℝ := L.s + L.k
noncomputable def Letters.wallR (L : Letters) : ℝ := 1 / (1 - L.r) - L.s

/-- The coefficients on `l`, `m`, `w` of the vector `α v + γ e + κ w`. -/
noncomputable def mv (L : Letters) (α γ κ : ℝ) : ℝ × ℝ × ℝ := (α, -L.s * α + γ, -(1 - L.s) * α - γ + κ)

theorem mv_uM (L : Letters) : L.uM = mv L 1 0 L.c := by
  unfold Letters.uM mv Letters.c; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
theorem mv_uW (L : Letters) : L.uW = mv L 1 L.sk L.K := by
  unfold Letters.uW mv Letters.sk Letters.K; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
theorem mv_uL (L : Letters) : L.uL = mv L (-1) L.gap L.E := by
  unfold Letters.uL mv Letters.gap Letters.E; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
theorem mv_l (L : Letters) : (1, 0, 0) = mv L 1 L.s 1 := by
  unfold mv; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
theorem mv_m (L : Letters) : (0, 1, 0) = mv L 0 1 1 := by
  unfold mv; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
theorem mv_w (L : Letters) : vw = mv L 0 0 1 := by
  unfold mv vw; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The inner product in the letters. -/
theorem dot_mv (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (α γ κ α' γ' κ' : ℝ) :
    L.dot (mv L α γ κ) (mv L α' γ' κ') =
      Q * (α * α' * A - (α * γ' + γ * α') * S + (α * κ' + κ * α') * B + γ * γ' - (γ * κ' + κ * γ') * β + κ * κ' * T) := by
  simp only [Letters.dot, mv, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring

theorem exists_letters (G : Gram L) : ∃ Q A B S β T, Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β := by
  obtain ⟨Q, A, P, T, b, β, F⟩ := exists_flat G
  refine ⟨Q, A + (L.s - b) ^ 2, P + (L.s - b) * β, L.s - b, β, T + β ^ 2, ?_⟩
  simpa only [add_sub_cancel_right, sub_sub_cancel] using F

theorem dlt_pos (S0 : Shape L) : 0 < L.dlt := one_div_pos.2 S0.pos.d1
theorem dlt_le (S0 : Shape L) : L.dlt ≤ 1 := (div_le_one S0.pos.d1).2 S0.d1
theorem d1_dlt (S0 : Shape L) : L.d1 * L.dlt = 1 := mul_one_div_cancel S0.pos.d1.ne'
theorem lam_eq (S0 : Shape L) : L.lam = L.E + L.dlt := by
  unfold Letters.lam Letters.D1 Letters.E Letters.p Letters.q Letters.dlt
  have := S0.pos.d1.ne'
  field_simp
  ring
theorem om_tau (S0 : Shape L) : L.om = L.K + L.tau := om_eq S0.pos
theorem mu_gee (S0 : Shape L) : L.mu = L.c + L.gee := mu_eq S0.pos

/-! ### The rows -/

/-- The linear rows. -/
structure MasterRows (L : Letters) (A B S β T : ℝ) : Prop where
  B0 : 0 ≤ B
  TG : β ^ 2 < T
  S0 : 0 ≤ S
  S1 : S ≤ L.s + L.t - 1
  β0 : 0 < β
  Sβ : S + β < L.s
  j0 : 0 ≤ L.E * β - S - L.gap
  V0 : 0 ≤ A + L.c * B - L.zet * (S + L.c * β)
  V1 : A + L.c * B - L.zet * (S + L.c * β) ≤ (1 - L.q) * (S + L.c * β)
  Xj : L.wallR * (L.E * β - S - L.gap) ≤ A + L.gap * S - L.E * B
  L0 : 0 ≤ L.dlt * (L.E * T - B - L.gap * β) - (A + L.gap * S - L.E * B) - (L.s + L.d2 * L.dlt) * (L.E * β - S - L.gap)
  M0 : 0 ≤ A + L.c * B + L.dlt * (B + L.c * T) - (L.s + L.d2 * L.dlt) * (S + L.c * β)
  row3 : ∀ n, L.dlt ≤ n → 1 - L.q < n → n ≤ 1 →
    A + (L.dlt + n) * B + n * L.dlt * T ≤ (L.zet + n) * (S + L.gap + L.dlt * β) - L.gap * (S + n * β)

theorem small_mul {y a e : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (e0 : 0 ≤ e) (a1 : a ≤ 1 + e) (h : e < 1 - y) : y * a < 1 := by
  have h1 := mul_le_mul_of_nonneg_left a1 y0
  have h2 := mul_le_of_le_one_left e0 y1
  linarith

example : (1 / 2 : ℝ) * 1 < 1 := small_mul (e := 0) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- The cap `6` is not lower than the hub at the apex of the triangle of the views through the hub. -/
theorem apexM (S0 : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uM (1, L.d2 * L.dlt, -(1 - L.dlt + L.d2 * L.dlt)) := by
  have P := S0.pos
  have T' := S0.ratios
  have δ0 := dlt_pos S0
  have δ1 := dlt_le S0
  have dδ := d1_dlt S0
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + (L.d2 - 1) * L.dlt := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hN]; linarith [mul_nonneg (sub_nonneg.2 S0.d2) δ0.le]
  have N0 : 0 < N := by linarith
  obtain ⟨a0, ha0⟩ : ∃ a, a = 1 / N := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ a, a = L.d2 * L.dlt / N := ⟨_, rfl⟩
  have a00 : 0 < a0 := by rw [ha0]; positivity
  have c00 : 0 < c0 := by rw [hc0]; have := P.d2; positivity
  have a01 : a0 ≤ 1 := by rw [ha0]; exact (div_le_one N0).2 N1
  have c01 : c0 ≤ 1 := by rw [hc0]; refine (div_le_one N0).2 ?_; rw [hN]; linarith
  have sum : a0 + c0 - 1 = L.dlt / N := by
    rw [ha0, hc0]; field_simp; rw [hN]; ring
  have e1 : L.d1 * (a0 + c0 - 1) = a0 := by rw [sum, ha0, ← mul_div_assoc, dδ]
  have e2 : L.d2 * (a0 + c0 - 1) = c0 := by rw [sum, hc0, mul_div_assoc]
  have q0 : 0 < L.q := T'.t0.trans T'.tq
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  obtain ⟨ε, ε0, ε1⟩ := exists_between (show (0 : ℝ) < min (1 - L.q) (1 - L.r) from lt_min (by linarith [T'.q1]) (by linarith [T'.r1]))
  obtain ⟨εq, εr⟩ := lt_min_iff.1 ε1
  have key : 0 ≤ L.dot L.uM (a0, c0, -1) / L.mu := by
    refine lim0 (b := L.dot L.uM (ε, ε, 0) / L.mu) fun θ θ0 θ1 => ?_
    have p0 : 0 < θ * ε := mul_pos θ0 ε0
    have p1 : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
    have k1 : a0 + θ * ε < L.d1 * ((a0 + θ * ε) + (c0 + θ * ε) - 1) := by
      have e : L.d1 * ((a0 + θ * ε) + (c0 + θ * ε) - 1) = a0 + 2 * (L.d1 * (θ * ε)) := by linear_combination e1
      have := le_mul_of_one_le_left p0.le S0.d1
      rw [e]; linarith
    have k2 : c0 + θ * ε < L.d2 * ((a0 + θ * ε) + (c0 + θ * ε) - 1) := by
      have e : L.d2 * ((a0 + θ * ε) + (c0 + θ * ε) - 1) = c0 + 2 * (L.d2 * (θ * ε)) := by linear_combination e2
      have := le_mul_of_one_le_left p0.le S0.d2
      rw [e]; linarith
    have k3 : L.b13 * (a0 + θ * ε) < L.d1 := by
      have e : L.b13 = L.d1 * L.q := (mul_div_cancel₀ _ P.d1.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := a0 + θ * ε) q0.le T'.q1.le p0.le (by linarith) (by linarith)) P.d1
      rw [e, mul_assoc]; linarith
    have k4 : L.b23 * (c0 + θ * ε) < L.d2 := by
      have e : L.b23 = L.d2 * L.r := (mul_div_cancel₀ _ P.d2.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := c0 + θ * ε) r0.le T'.r1.le p0.le (by linarith) (by linarith)) P.d2
      rw [e, mul_assoc]; linarith
    have k5 : L.d3 * (a0 + θ * ε) < L.b31 := by
      have e : L.d3 = L.b31 * L.t := (mul_div_cancel₀ _ P.b31.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := a0 + θ * ε) T'.t0.le (T'.tq.trans T'.q1).le p0.le (by linarith)
        (by linarith [T'.tq])) P.b31
      rw [e, mul_assoc]; linarith
    have k6 : L.d3 * (c0 + θ * ε) < L.b32 := by
      have e : L.d3 = L.b32 * L.η := (mul_div_cancel₀ _ P.b32.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := c0 + θ * ε) T'.h0.le (T'.hr.trans T'.r1).le p0.le (by linarith)
        (by linarith [T'.hr])) P.b32
      rw [e, mul_assoc]; linarith
    have k := (R.p123.hubQuad (a0 + θ * ε) (c0 + θ * ε) (by linarith) (by linarith) k1 k2 k3 k4 k5 k6).2.1
    rw [h_six P] at k
    refine k.trans_eq ?_
    simp only [Letters.dot]; ring
  have k := mul_nonneg (mul_nonneg key P.mu.le) N0.le
  rw [div_mul_cancel₀ _ P.mu.ne'] at k
  refine k.trans_eq ?_
  have h1 : N * a0 = 1 := by rw [ha0]; exact mul_one_div_cancel N0.ne'
  have h2 : N * c0 = L.d2 * L.dlt := by rw [hc0]; exact mul_div_cancel₀ _ N0.ne'
  have e : ((1 : ℝ), L.d2 * L.dlt, -(1 - L.dlt + L.d2 * L.dlt)) = (N * a0, N * c0, -N) := by
    rw [h1, h2]; refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; rw [hN]; ring
  rw [e]
  simp only [Letters.dot]; ring

/-- The cap `5` is not lower than the corner `3` on a side of the triangle of the views through the hub. -/
theorem sideL (S0 : Shape L) (R : Rows30 L) {n : ℝ} (nd : L.dlt ≤ n) (nq : 1 - L.q < n) (n1 : n ≤ 1) :
    L.lam * L.dot vw (1, L.q - 1 + n, -L.q) ≤ L.dot L.uL (1, L.q - 1 + n, -L.q) := by
  have P := S0.pos
  have T' := S0.ratios
  have q0 : 0 < L.q := T'.t0.trans T'.tq
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  have dn : 1 ≤ L.d1 * n := by
    have := mul_le_mul_of_nonneg_left nd P.d1.le
    rwa [d1_dlt S0] at this
  have n0 : 0 < n := (dlt_pos S0).trans_le nd
  obtain ⟨ε, ε0, ε1⟩ := exists_between (show (0 : ℝ) < min ((1 - L.q) / 2) ((1 - L.r) / 2) from
    lt_min (by linarith [T'.q1]) (by linarith [T'.r1]))
  obtain ⟨εq, εr⟩ := lt_min_iff.1 ε1
  obtain ⟨a0, ha0⟩ : ∃ a, a = 1 / L.q := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ a, a = (L.q - 1 + n) / L.q := ⟨_, rfl⟩
  have qa : L.q * a0 = 1 := by rw [ha0]; exact mul_one_div_cancel q0.ne'
  have qc : L.q * c0 = L.q - 1 + n := by rw [hc0]; exact mul_div_cancel₀ _ q0.ne'
  have a01 : 1 < a0 := by rw [ha0]; exact (one_lt_div q0).2 T'.q1
  have c00 : 0 < c0 := by rw [hc0]; exact div_pos (by linarith) q0
  have c01 : c0 ≤ 1 := by rw [hc0]; exact (div_le_one q0).2 (by linarith)
  have sum : a0 + c0 - 1 = n / L.q := by rw [ha0, hc0]; field_simp; ring
  have nq1 : n ≤ n / L.q := (le_div_iff₀ q0).2 (mul_le_of_le_one_right n0.le T'.q1.le)
  have key : 0 ≤ L.dot L.uL (a0, c0, -1) / L.lam - L.dot vw (a0, c0, -1) := by
    refine lim0 (b := L.dot L.uL (-ε, 2 * ε, 0) / L.lam - L.dot vw (-ε, 2 * ε, 0)) fun θ θ0 θ1 => ?_
    have p0 : 0 < θ * ε := mul_pos θ0 ε0
    have p1 : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
    obtain ⟨u, hu⟩ : ∃ u, u = θ * ε := ⟨_, rfl⟩
    have u0 : 0 < u := hu ▸ p0
    have ue : u ≤ ε := hu ▸ p1
    have k1 : a0 - u < L.d1 * ((a0 - u) + (c0 + 2 * u) - 1) := by
      have e : L.d1 * ((a0 - u) + (c0 + 2 * u) - 1) = L.d1 * n / L.q + L.d1 * u := by
        rw [mul_div_assoc, ← sum]; ring
      have h1 : a0 ≤ L.d1 * n / L.q := by rw [ha0]; exact div_le_div_of_nonneg_right dn q0.le
      have := mul_pos P.d1 u0
      rw [e]; linarith
    have k2 : c0 + 2 * u < L.d2 * ((a0 - u) + (c0 + 2 * u) - 1) := by
      have e : L.d2 * ((a0 - u) + (c0 + 2 * u) - 1) = L.d2 * (a0 + c0 - 1) + L.d2 * u := by ring
      have s0 : 0 ≤ a0 + c0 - 1 := by linarith
      have h1 := le_mul_of_one_le_left s0 S0.d2
      have h2 := le_mul_of_one_le_left u0.le S0.d2
      have h3 : 1 - L.q ≤ a0 - 1 := by
        have := mul_nonneg (sub_nonneg.2 T'.q1.le) (sub_nonneg.2 a01.le)
        linarith
      rw [e]; linarith
    have au : 0 < a0 - u := by linarith [T'.q1]
    have k3 : L.b13 * (a0 - u) < L.d1 := by
      have e : L.b13 = L.d1 * L.q := (mul_div_cancel₀ _ P.d1.ne').symm
      have h : L.q * (a0 - u) < 1 := by rw [mul_sub, qa]; linarith [mul_pos q0 u0]
      have := mul_lt_mul_of_pos_left h P.d1
      rw [e, mul_assoc]; linarith
    have k4 : L.b23 * (c0 + 2 * u) < L.d2 := by
      have e : L.b23 = L.d2 * L.r := (mul_div_cancel₀ _ P.d2.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := c0 + 2 * u) r0.le T'.r1.le (show 0 ≤ 2 * u by linarith) (by linarith)
        (by linarith)) P.d2
      rw [e, mul_assoc]; linarith
    have k5 : L.d3 * (a0 - u) < L.b31 := by
      have e : L.d3 = L.b31 * L.t := (mul_div_cancel₀ _ P.b31.ne').symm
      have h : L.t * (a0 - u) < 1 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right T'.tq au) (by rw [mul_sub, qa]; linarith [mul_pos q0 u0])
      have := mul_lt_mul_of_pos_left h P.b31
      rw [e, mul_assoc]; linarith
    have k6 : L.d3 * (c0 + 2 * u) < L.b32 := by
      have e : L.d3 = L.b32 * L.η := (mul_div_cancel₀ _ P.b32.ne').symm
      have := mul_lt_mul_of_pos_left (small_mul (a := c0 + 2 * u) T'.h0.le (T'.hr.trans T'.r1).le (show 0 ≤ 2 * u by linarith)
        (by linarith) (by linarith [T'.hr])) P.b32
      rw [e, mul_assoc]; linarith
    have k := (R.p123.hubQuad (a0 - u) (c0 + 2 * u) au (by linarith) k1 k2 k3 k4 k5 k6).2.2.1
    rw [h_three, h_five P] at k
    refine (sub_nonneg.2 k).trans_eq ?_
    rw [hu]
    simp only [Letters.dot, vw]; ring
  have k := mul_nonneg (mul_nonneg key P.lam.le) q0.le
  have e : (L.dot L.uL (a0, c0, -1) / L.lam - L.dot vw (a0, c0, -1)) * L.lam * L.q =
      L.q * L.dot L.uL (a0, c0, -1) - L.lam * (L.q * L.dot vw (a0, c0, -1)) := by
    have := P.lam.ne'
    field_simp
  have h1 : ∀ f : ℝ × ℝ × ℝ, L.q * L.dot f (a0, c0, -1) = L.dot f (1, L.q - 1 + n, -L.q) := fun f => by
    have e : ((1 : ℝ), L.q - 1 + n, -L.q) = (L.q * a0, L.q * c0, -L.q) := by rw [qa, qc]
    rw [e]; simp only [Letters.dot]; ring
  rw [e, h1, h1] at k
  exact sub_nonneg.1 k

/-- **The rows.** -/
theorem masterRows (M : Model x L) (S0 : Shape L) (R : Rows30 L)
    (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (hN : ¬ IsLocallyRupert (univ.image x)) : MasterRows L A B S β T := by
  have P := S0.pos
  have T' := S0.ratios
  have Q0 := F.Q0
  have pos : ∀ {Y X : ℝ}, 0 ≤ Y → Y = Q * X → 0 ≤ X := fun h e => nonneg_of_mul_nonneg_right (by rw [← e]; exact h) Q0
  obtain ⟨Q', A', P', T'', b, b', F', H⟩ := exists_flatRows S0 M.gram R
  -- the two coordinate systems agree
  have eQ : Q' = Q := by
    have h1 := F'.g22; have h2 := F'.g33; have h3 := F'.g23
    have k1 := F.g22; have k2 := F.g33; have k3 := F.g23
    linear_combination -h1 - h2 + 2 * h3 + k1 + k2 - 2 * k3
  rw [eQ] at F'
  have eβ : b' = β := by
    have h : Q * b' = Q * β := by linear_combination -F.g23 + F.g33 + F'.g23 - F'.g33
    exact mul_left_cancel₀ Q0.ne' h
  rw [eβ] at F' H
  have eT : T'' = T - β ^ 2 := by
    have h : Q * T'' = Q * (T - β ^ 2) := by linear_combination -F'.g33 + F.g33
    exact mul_left_cancel₀ Q0.ne' h
  rw [eT] at F' H
  have eb : b = L.s - S := by
    have h : Q * b = Q * (L.s - S) := by linear_combination -F'.g12 + F'.g13 + F.g12 - F.g13
    exact mul_left_cancel₀ Q0.ne' h
  rw [eb] at F' H
  have eP : P' = B - S * β := by
    have h : Q * P' = Q * (B - S * β) := by linear_combination -F'.g13 + F.g13
    exact mul_left_cancel₀ Q0.ne' h
  rw [eP] at F' H
  have eA : A' = A - S ^ 2 := by
    have h : Q * A' = Q * (A - S ^ 2) := by linear_combination -F'.g11 + F.g11
    exact mul_left_cancel₀ Q0.ne' h
  rw [eA] at H
  have B0 : 0 ≤ B := by
    have k := (metric S0 M.gram R).x0
    exact pos k (by simp only [Letters.x, Letters.dot, Letters.vn, vw, F.g13, F.g23, F.g33]; ring)
  have j0 : 0 ≤ L.E * β - S - L.gap := by
    have := H.j0; unfold Letters.gap; linarith
  have low : 0 ≤ A + L.c * B - L.zet * (S + L.c * β) := by
    have k := chordRowLow S0 R
    exact pos k (by simp only [Letters.zet, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have high : A + L.c * B - L.zet * (S + L.c * β) ≤ (1 - L.q) * (S + L.c * β) := by
    have k := chordRowHigh S0 M hN
    have e : L.dot L.uM (1, 0, -1) = Q * (A + L.c * B - L.s * (S + L.c * β)) := by
      simp only [Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    rw [e] at k
    have := nonpos_of_mul_nonpos_right k Q0
    unfold Letters.zet; linarith
  have cap : L.wallR * (L.E * β - S - L.gap) ≤ A + L.gap * S - L.E * B := by
    have r1 : 0 < 1 - L.r := sub_pos.2 T'.r1
    have k := chordRowCap S0 R
    have e : L.dot L.uL (-(1 - L.r), 1, -L.r) =
        Q * ((1 - L.r) * (A + L.gap * S - L.E * B) - L.c * (L.E * β - S - L.gap)) := by
      simp only [Letters.gap, Letters.uL, Letters.c, Letters.E, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    rw [e] at k
    have k' := sub_nonneg.1 (pos k rfl)
    have eR : (1 - L.r) * L.wallR = L.c := by
      rw [Letters.wallR, Letters.c]; field_simp; ring
    refine le_of_mul_le_mul_left ?_ r1
    rw [← mul_assoc, eR]; exact k'
  have hub : 0 ≤ L.dlt * (L.E * T - B - L.gap * β) - (A + L.gap * S - L.E * B) - (L.s + L.d2 * L.dlt) * (L.E * β - S - L.gap) := by
    have k := mul_le_mul_of_nonneg_left H.hub (dlt_pos S0).le
    have dδ := d1_dlt S0
    have e1 : L.dlt * (L.d1 * (A - S ^ 2) + (B - S * β) + (L.E * β - (L.p - (L.s - S))) * (L.d1 * (L.s - S) + L.d2 - β)) =
        (A - S ^ 2) + L.dlt * (B - S * β) + (L.E * β - (L.p - (L.s - S))) * ((L.s - S) + L.dlt * L.d2 - L.dlt * β) := by
      linear_combination (A - S ^ 2 + (L.E * β - (L.p - (L.s - S))) * (L.s - S)) * dδ
    have e2 : L.dlt * (L.E * (L.d1 * (B - S * β) + (T - β ^ 2))) = L.E * (B - S * β) + L.dlt * L.E * (T - β ^ 2) := by
      linear_combination L.E * (B - S * β) * dδ
    rw [e1, e2] at k
    unfold Letters.gap; linear_combination k
  have m0 : 0 ≤ A + L.c * B + L.dlt * (B + L.c * T) - (L.s + L.d2 * L.dlt) * (S + L.c * β) := by
    have k := apexM S0 R
    exact pos k (by simp only [Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring)
  have TG : β ^ 2 < T := sub_pos.1 (chordDet M.gram F).1
  refine ⟨B0, TG, by linarith [H.bs], by linarith [H.tb], H.β0, by linarith [H.βb], j0, low, high, cap, hub, m0,
    fun n nd nq n1 => ?_⟩
  have k := sub_nonneg.2 (sideL S0 R nd nq n1)
  have e : L.dot L.uL (1, L.q - 1 + n, -L.q) - L.lam * L.dot vw (1, L.q - 1 + n, -L.q) =
      Q * ((L.zet + n) * (S + L.gap + L.dlt * β) - L.gap * (S + n * β) - (A + (L.dlt + n) * B + n * L.dlt * T)) := by
    rw [lam_eq S0]
    simp only [Letters.zet, Letters.gap, vw, Letters.uL, Letters.E, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  rw [e] at k
  exact sub_nonneg.1 (pos k rfl)

/-! ### A bound from the row `M₀` -/

section Algebra

variable {z d δ c q s p d2 E : ℝ}

/-- The row `M₀` as a lower bound. -/
theorem masterFour (ez : z = s + q - 1)
    (M0 : 0 ≤ A + c * B + δ * (B + c * T) - (s + d2 * δ) * (S + c * β)) :
    (1 - q + δ * (d2 - 1)) * (S + c * β) ≤ A + c * B - z * (S + c * β) + δ * (B + c * T - (S + c * β)) := by
  subst ez; linear_combination M0

example := masterFour (z := 0) (δ := 0) (c := 0) (q := 1) (s := 0) (d2 := 0) (A := 0) (B := 0) (S := 0) (β := 0) (T := 0)
  (by norm_num) (by norm_num)

end Algebra

/-! ### The bounds -/

section Bounds

variable (S0 : Shape L) (H : MasterRows L A B S β T)
include S0 H

theorem boundG : 0 < S + L.c * β ∧ S + L.c * β < L.s := by
  have T' := S0.ratios
  have c0 := T'.c_bounds.1
  have c1 := T'.c_bounds.2
  have := mul_le_mul_of_nonneg_right (show L.c ≤ 1 from c1) H.β0.le
  exact ⟨add_pos_of_nonneg_of_pos H.S0 (mul_pos c0 H.β0), by linarith [H.Sβ]⟩

theorem boundJ : (L.d2 - 1) * (S + L.c * β) ≤ B + L.c * T - (S + L.c * β) ∧ 0 ≤ B + L.c * T - (S + L.c * β) := by
  have δ0 := dlt_pos S0
  have G0 := (boundG S0 H).1
  have four := masterFour (d2 := L.d2) (z := L.zet) rfl H.M0
  have h : L.dlt * ((L.d2 - 1) * (S + L.c * β)) ≤ L.dlt * (B + L.c * T - (S + L.c * β)) := by linarith [H.V1]
  have h' := le_of_mul_le_mul_left h δ0
  exact ⟨h', (mul_nonneg (sub_nonneg.2 S0.d2) G0.le).trans h'⟩

theorem boundA : A ≤ L.s * (S + L.c * β) ∧ A < L.s ^ 2 := by
  have T' := S0.ratios
  have h : A ≤ L.s * (S + L.c * β) := by
    have h1 := mul_nonneg T'.c_bounds.1.le H.B0
    have h2 := H.V1
    unfold Letters.zet at h2
    change 0 ≤ L.c * B at h1
    linarith
  refine ⟨h, h.trans_lt ?_⟩
  rw [sq]
  exact mul_lt_mul_of_pos_left (boundG S0 H).2 T'.s0

theorem boundX : 0 ≤ A + L.gap * S - L.E * B ∧ A + L.gap * S - L.E * B ≤ L.p * L.s := by
  have T' := S0.ratios
  have r1 : 0 < 1 - L.r := sub_pos.2 T'.r1
  have R0 : 0 ≤ L.wallR := by
    have : 1 ≤ 1 / (1 - L.r) := (one_le_div r1).2 (by linarith [T'.h0, T'.hr])
    unfold Letters.wallR; linarith [T'.sp, T'.p1]
  have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
  have d0 : 0 ≤ L.gap := sub_nonneg.2 T'.sp.le
  refine ⟨(mul_nonneg R0 H.j0).trans H.Xj, ?_⟩
  have h1 := (boundA S0 H).1.trans (mul_le_mul_of_nonneg_left (boundG S0 H).2.le T'.s0.le)
  have h2 := mul_le_mul_of_nonneg_left (show S ≤ L.s by linarith [H.Sβ, H.β0]) d0
  have h3 := mul_nonneg E0.le H.B0
  have e : L.p * L.s = L.s * L.s + L.gap * L.s := by unfold Letters.gap; ring
  linarith

end Bounds
theorem eventually_right {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε :=
  ((hg.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

end Minimality.TricappedRows
