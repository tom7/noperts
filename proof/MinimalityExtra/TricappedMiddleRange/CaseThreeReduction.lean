module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThreeDefinitions
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafU1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafM1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafM2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO3
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO4
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN3

/-!
# The third case of the half `vbar < c`: reduction to certificates

The inequality `rW ≥ 0` is moved along `Y` to the two ends `Y = m` and `Y = min x 1`, with the same multipliers at both ends. The propositions `Open..`, `Low3`, `Low4` are the
hypotheses of `S3_of_cases`; `CaseThree.lean` proves them.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

/-- OPEN. `x ≤ 1`, upper end `Y = x`, `rb < 0`, with the same `lam` as in the proved `M2`. -/
abbrev OpenU2 : Prop := ∀ {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gD : 0 ≤ rD A V i β H c Z w (x - p))
    (gnbc : 0 ≤ 1 - 1 - rb x t A L V k H c Z p) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gbm : 0 ≤ rb x t A L V k H c Z (x - m)),
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p

/-- OPEN. `x ≥ 1`, lower end `Y = m`, `rD < 0`, `rb < 0` at the upper end. -/
abbrev OpenN4 : Prop := ∀ {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gx1 : 0 ≤ x - 1)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnD1 : 0 ≤ 1 - 1 - rD A V i β H c Z w 1)
    (gnb1 : 0 ≤ 1 - 1 - rb x t A L V k H c Z (x - 1)) (gbc : 0 ≤ rb x t A L V k H c Z p),
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p - H * rD A V i β H c Z w (x - p)

/-- OPEN. `x ≤ 1`, upper end with `rD < 0`, `rb ≥ 0`. -/
abbrev Low3 : Prop := ∀ {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1) (gb : 0 ≤ rb x t A L V k H c Z 0) (gD : rD A V i β H c Z w x < 0),
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m

/-- OPEN. `x ≤ 1`, upper end with `rD < 0`, `rb < 0`. -/
abbrev Low4 : Prop := ∀ {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1) (gb : rb x t A L V k H c Z 0 < 0) (gD : rD A V i β H c Z w x < 0),
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m

theorem rD_affine {A V i β H c Z w y : ℝ} : rD A V i β H c Z w y
    = rD A V i β H c Z w 0 + (rD A V i β H c Z w 1 - rD A V i β H c Z w 0) * y := by
  unfold rD; ring

/-- `rD` decreases in `y`. -/
theorem rD_anti {A V i β H c Z w y z B : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hw : 0 ≤ w)
    (eB : B = 1 + H) (ei : i = B + β) (hl : H ≤ c * i - w) (h : z ≤ y) :
    rD A V i β H c Z w y ≤ rD A V i β H c Z w z := by
  obtain ⟨l, hl'⟩ : ∃ l, l = c * i - w := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - c := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + H + c * β + d * w := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 1 := by linarith
  have l0 : H ≤ l := by linarith
  have i0 : 0 ≤ i := by rw [ei, eB]; positivity
  have C1 : 2 * (d * H) ≤ C := by
    have h1 : C = (l - H) + w * (1 + d) + d * (1 + H) + H := by rw [hC, hl', hd, ei, eB]; ring
    have h2 : d * H ≤ H := by nlinarith
    have h3 : 0 ≤ w * (1 + d) := by positivity
    nlinarith
  have key : 0 ≤ C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H := by
    have e : C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H
        = (l - H) * (i * (C - d * H) + d * H * H) + H * (i * (C - 2 * (d * H)) + d * H * (C + H)) := by
      rw [ei, eB]; ring
    have h1 : 0 ≤ C - 2 * (d * H) := by linarith
    have h0 : 0 ≤ d * H := by positivity
    have h2 : 0 ≤ C - d * H := by linarith
    have h3 : 0 ≤ C := by linarith
    have h4 : 0 ≤ l - H := by linarith
    rw [e]; positivity
  have e : rD A V i β H c Z w z - rD A V i β H c Z w y
      = (C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H) * (y - z) := by
    unfold rD; rw [hC, hl', hd]; ring
  have : 0 ≤ (C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H) * (y - z) :=
    mul_nonneg key (by linarith)
  linarith

/-- A combination `rW - lam rb - mu rD` with `lam, mu ≥ 0` is concave in `p`. -/
theorem comb_nonneg {x t A V k U B i L β H c Z w m p u n lam mu : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hK : 0 ≤ A + Z) (hla : 0 ≤ lam)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eB : B = 1 + H) (eU : U = c * (1 + β)) (ek : k = H + U) (h1 : u ≤ p) (h2 : p ≤ n)
    (hu : 0 ≤ rW x t A V k U B β H c Z w m u - lam * rb x t A L V k H c Z u - mu * rD A V i β H c Z w (x - u))
    (hn : 0 ≤ rW x t A V k U B β H c Z w m n - lam * rb x t A L V k H c Z n - mu * rD A V i β H c Z w (x - n)) :
    0 ≤ rW x t A V k U B β H c Z w m p - lam * rb x t A L V k H c Z p - mu * rD A V i β H c Z w (x - p) := by
  have e : ∀ p', rW x t A V k U B β H c Z w m p' - lam * rb x t A L V k H c Z p'
        - mu * rD A V i β H c Z w (x - p')
      = (-(H * (A + Z) * (1 + H + c * H + U)) - lam * (H * (1 - c) * (A + Z))) * p' ^ 2
        + ((rW x t A V k U B β H c Z w m 1 - rW x t A V k U B β H c Z w m 0
            + H * (A + Z) * (1 + H + c * H + U))
          - lam * (rb x t A L V k H c Z 1 - rb x t A L V k H c Z 0 - H * (1 - c) * (A + Z))
          + mu * (rD A V i β H c Z w 1 - rD A V i β H c Z w 0)) * p'
        + (rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0
          - mu * (rD A V i β H c Z w 0 + (rD A V i β H c Z w 1 - rD A V i β H c Z w 0) * x)) := by
    intro p'
    rw [MinimalityExtra.TricappedMiddleRange.CaseTwo.rb_quad (p := p') eA, MinimalityExtra.TricappedMiddleRange.CaseTwo.rW_quad (p := p') et eA eB eU,
      rD_affine (y := x - p')]
    ring
  rw [e] at hu hn ⊢
  refine MinimalityExtra.TricappedMiddleRange.CaseTwo.quad_nonneg ?_ h1 h2 hu hn
  have hU : 0 ≤ U := by rw [eU]; positivity
  have a1 : 0 ≤ H * (A + Z) * (1 + H + c * H + U) := by positivity
  have d0 : 0 ≤ 1 - c := by linarith
  have a2 : 0 ≤ lam * (H * (1 - c) * (A + Z)) := by positivity
  linarith

/-- If a convex `rb` is `≥ 0` at `p` and `< 0` at the lower end, then it is `≥ 0` at the upper end. -/
theorem rb_upper {x t A V k L H c Z w p u n : ℝ} (hH : 0 ≤ H) (hc1 : c ≤ 1) (hK : 0 ≤ A + Z)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (h1 : u ≤ p) (h2 : p ≤ n)
    (hu : rb x t A L V k H c Z u < 0) (hb : 0 ≤ rb x t A L V k H c Z p) : 0 ≤ rb x t A L V k H c Z n := by
  by_contra hcon
  have hn : rb x t A L V k H c Z n < 0 := by linarith
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ rb x t A L V k H c Z u + s ≤ 0 ∧ rb x t A L V k H c Z n + s ≤ 0 :=
    ⟨min (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n)],
      by linarith [min_le_right (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n)]⟩
  have e : ∀ p', -rb x t A L V k H c Z p' - s = -(H * (1 - c) * (A + Z)) * p' ^ 2
      + -(rb x t A L V k H c Z 1 - rb x t A L V k H c Z 0 - H * (1 - c) * (A + Z)) * p'
      + (-rb x t A L V k H c Z 0 - s) := by
    intro p'; rw [MinimalityExtra.TricappedMiddleRange.CaseTwo.rb_quad (p := p') eA]; ring
  have a1 : 0 ≤ -rb x t A L V k H c Z u - s := by linarith
  have a2 : 0 ≤ -rb x t A L V k H c Z n - s := by linarith
  have d0 : 0 ≤ 1 - c := by linarith
  have : 0 ≤ -rb x t A L V k H c Z p - s := by
    rw [e] at a1 a2 ⊢
    refine MinimalityExtra.TricappedMiddleRange.CaseTwo.quad_nonneg ?_ h1 h2 a1 a2
    have : 0 ≤ H * (1 - c) * (A + Z) := by positivity
    linarith
  linarith

theorem rW_nonneg (U2 : OpenU2) (N4 : OpenN4) (L3 : Low3) (L4 : Low4) {x p m H β c Z w B i U k V t A L D : ℝ}
    (hp : 0 ≤ p) (hm : 0 < m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w)
    (hx : 0 < x) (hY1 : x - p ≤ 1) (hδ : 0 ≤ x - m - p)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D)
    (h3 : 0 ≤ 1 + β - t * U - m) (hs : 0 ≤ i * Z - A * (w - β)) (hl : 0 ≤ c * i - w - H)
    (hb : 0 ≤ rb x t A L V k H c Z p) (hD : 0 ≤ rD A V i β H c Z w (x - p)) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have V0 : 0 < V := by rw [eV]; positivity
  have t0 : 0 < t := by rw [et]; positivity
  have A0 : 0 < A := by rw [eA]; positivity
  have U0 : 0 < U := by rw [eU]; positivity
  have K0 : 0 ≤ A + Z := by positivity
  have d0 : 0 ≤ 1 - c := by linarith
  have j0 : 0 ≤ 1 - c * t := by
    have h : 0 ≤ (1 + β) * (1 - c * t) := by
      have h' : t * U = (1 + β) * (c * t) := by rw [eU]; ring
      rw [h'] at h3; linarith
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have m1 : m ≤ 1 := by linarith
  have q1 : ∀ p', 0 ≤ L * (x - m - p') - Z * D + L * (p' + t * H) := by
    intro p'
    have : L * (x - m - p') - Z * D + L * (p' + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
    rw [this, hq]; simp
  have q2 : ∀ p', 0 ≤ Z * D - L * (x - m - p') - L * (p' + t * H) := by
    intro p'
    have : Z * D - L * (x - m - p') - L * (p' + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
    rw [this, hq]; simp
  obtain ⟨n, hn⟩ : ∃ n, n = x - m := ⟨_, rfl⟩
  have en : x = m + n := by linarith
  have n0 : 0 ≤ n := by linarith
  have pn : p ≤ n := by linarith
  have En : 0 ≤ 1 - (x - n) := by linarith
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have em : m = 1 - (1 - m) := by ring
  have ex1 : x = 1 + (x - 1) := by ring
  have m1' : 0 ≤ 1 - m := by linarith
  have la0 : 0 ≤ (x + Z) * H + w := by positivity
  have xn : x - n = m := by linarith
  have nn : x - m = n := by linarith
  have x0' : x - 0 = x := by ring
  have x1' : x - (x - 1) = 1 := by ring
  have Dn : 0 ≤ rD A V i β H c Z w (x - n) :=
    hD.trans (rD_anti hH.le hβ hc.le hc1.le hw eB ei (by linarith) (by linarith))
  have Dm : 0 ≤ rD A V i β H c Z w m := by rwa [xn] at Dn
  have two : ∀ {f : ℝ}, f < 0 → 0 ≤ 1 - 1 - f := by intro f h; linarith
  have fin : ∀ {lam mu : ℝ}, 0 ≤ lam → 0 ≤ mu →
      0 ≤ rW x t A V k U B β H c Z w m p - lam * rb x t A L V k H c Z p - mu * rD A V i β H c Z w (x - p) →
      0 ≤ rW x t A V k U B β H c Z w m p := by
    intro lam mu h1 h2 h
    have a1 := mul_nonneg h1 hb
    have a2 := mul_nonneg h2 hD
    linarith
  have C : ∀ {u lam mu : ℝ}, u ≤ p → 0 ≤ lam → 0 ≤ mu →
      0 ≤ rW x t A V k U B β H c Z w m u - lam * rb x t A L V k H c Z u - mu * rD A V i β H c Z w (x - u) →
      0 ≤ rW x t A V k U B β H c Z w m n - lam * rb x t A L V k H c Z n - mu * rD A V i β H c Z w (x - n) →
      0 ≤ rW x t A V k U B β H c Z w m p := by
    intro u lam mu hu h1 h2 h3 h4
    exact fin h1 h2 (comb_nonneg hH.le hβ hc.le hc1.le K0 h1 eV et eA eL eB eU ek hu pn h3 h4)
  rcases le_total x 1 with hx1 | hx1
  · have E0 : 0 ≤ 1 - (x - 0) := by linarith
    have X0 : 0 ≤ 1 - x := by linarith
    rcases lt_or_ge (rD A V i β H c Z w x) 0 with hDx | hDx <;>
      rcases lt_or_ge (rb x t A L V k H c Z 0) 0 with hbx | hbx
    · obtain ⟨lam, mu, h1, h2, h3', h4'⟩ := L4 hm.le hH hβ hc hc1 hZ hw (by linarith) eB ei eU ek eV et eA eL eD hq j0 h3
        hl hs Dm hx1 hbx hDx
      exact C hp h1 h2 (by rw [x0']; exact h3') (by rw [xn, ← nn]; exact h4')
    · obtain ⟨lam, mu, h1, h2, h3', h4'⟩ := L3 hm.le hH hβ hc hc1 hZ hw (by linarith) eB ei eU ek eV et eA eL eD hq j0 h3
        hl hs Dm hx1 hbx hDx
      exact C hp h1 h2 (by rw [x0']; exact h3') (by rw [xn, ← nn]; exact h4')
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eV et eA eL hp pn hbx hb
      have a1 := U2 hm.le hH.le hβ hc.le hZ.le hw n0 z0 en eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x0']; exact hDx) (two hbx) Dm (by rw [nn]; exact bn)
      have a2 := M2 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx (two hbx) bn
      exact C hp la0 (mu := 0) le_rfl (by linarith) (by linarith)
    · have a1 := U1 hm.le hH.le hβ hc.le hZ.le hw n0 z0 en eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x0']; exact hDx) hbx
      have a2 := M1 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx hbx
      exact C hp (lam := 0) (mu := 0) le_rfl le_rfl (by linarith) (by linarith)
  · have E0 : 0 ≤ 1 - (x - (x - 1)) := by linarith
    have X0 : 0 ≤ x - 1 := by linarith
    have hp' : x - 1 ≤ p := by linarith
    rcases lt_or_ge (rD A V i β H c Z w 1) 0 with hDx | hDx <;>
      rcases lt_or_ge (rb x t A L V k H c Z (x - 1)) 0 with hbx | hbx
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eV et eA eL hp' pn hbx hb
      have a1 := O4 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact two hDx) Dm (two hbx) (by rw [nn]; exact bn)
      have a2 := N4 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn (two hDx) (two hbx) bn
      exact C hp' la0 (mu := H) hH.le a1 a2
    · have a1 := O3 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact two hDx) Dm hbx
      have a2 := N3 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn (two hDx) hbx
      exact C hp' (lam := 0) le_rfl hH.le (by linarith) (by linarith)
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eV et eA eL hp' pn hbx hb
      have a1 := O2 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact hDx) (two hbx) Dm (by rw [nn]; exact bn)
      have a2 := N2 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx (two hbx) bn
      exact C hp' la0 (mu := 0) le_rfl (by linarith) (by linarith)
    · have a1 := O1 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact hDx) hbx
      have a2 := N1 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx hbx
      exact C hp' (lam := 0) (mu := 0) le_rfl le_rfl (by linarith) (by linarith)

/-- `(d)` implies its linear consequence `rD ≥ 0`. -/
theorem rD_nonneg {Y A V i β H c Z w B K₀ l d Fb Cb : ℝ} (hY : 0 < Y) (hA : Y ≤ A) (hH : 0 < H)
    (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w)
    (eB : B = 1 + H) (ei : i = B + β) (eV : V = Z + w) (eK : K₀ = A + Z) (el : l = c * i - w) (ed : d = 1 - c)
    (eF : Fb = (c * i * V - d * H * Y) * K₀ + d * B * A * Z) (eC : Cb = c * i * K₀ + d * A * (B + w))
    (hl : H ≤ l)
    (hQ : 0 ≤ (H * d * (i + A) * w - l * (i * Y - H * A)) * Cb - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A))) :
    0 ≤ rD A V i β H c Z w Y := by
  have d0 : 0 < d := by rw [ed]; linarith
  have B0 : 0 < B := by rw [eB]; positivity
  have i0 : 0 < i := by rw [ei]; positivity
  have A0 : 0 < A := by linarith
  have K0 : 0 < K₀ := by rw [eK]; positivity
  have C0 : 0 < Cb := by rw [eC]; positivity
  have l0 : 0 < l := by linarith
  have b0 : 0 < H * i + l * (1 + β) := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + H + c * β + d * w := ⟨_, rfl⟩
  have C1 : 0 < C := by rw [hC]; positivity
  have e : rD A V i β H c Z w Y * Cb = C * ((H * d * (i + A) * w - l * (i * Y - H * A)) * Cb
      - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)))
      + (H * i + l * (1 + β)) * (d * Z) * (H * (Cb - d * Y * (B + w)) + c * i * w * (Z + B + w)) := by
    unfold rD; rw [hC, eF, eC, eK, el, ed, eV, ei, eB]; ring
  have h1 : 0 ≤ Cb - d * Y * (B + w) := by
    have h2 : Cb - d * Y * (B + w) = c * i * K₀ + d * (A - Y) * (B + w) := by rw [eC]; ring
    have h3 : 0 ≤ A - Y := by linarith
    rw [h2]; positivity
  have h2 := mul_nonneg C1.le hQ
  have h3 : 0 ≤ (H * i + l * (1 + β)) * (d * Z) * (H * (Cb - d * Y * (B + w)) + c * i * w * (Z + B + w)) := by
    positivity
  exact nonneg_of_mul_nonneg_left (by rw [e]; linarith) C0

/-- Case S3: `r ≤ 1` and `l ≥ H`, with the hypothesis `(d)`, `Qb ≥ 0`. -/
theorem S3_of_cases (U2 : OpenU2) (N4 : OpenN4) (L3 : Low3) (L4 : Low4) {Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea K₀ Fb Cb Qb : ℝ}
    (hY : 0 < Y) (hY1 : Y < 1) (hp : 0 ≤ p) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1)
    (hZ : 0 < Z) (hw : 0 ≤ w)
    (eV : V = Z + w) (ed : d = 1 - c) (eE : E = 1 - Y) (eB : B = 1 + H) (ei : i = B + β)
    (eU : U = c * (1 + β)) (ek : k = H + U) (ex : x = Y + p) (et : t = x + V) (eA : A = x + t * H)
    (eI : I = p + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k) (el : l = c * i - w)
    (eN : N = Y + k) (eN₀ : N₀ = d * Y + k) (eR : R = (k * V + d * (x * E + H * p)) / N₀)
    (eq : q = N * R - t * H * Y) (ee : e = t * Y - p) (eδ : δ = Z * D / L - I) (eM₀ : M₀ = Y - δ)
    (eF : F = q + A * (Y + H + c * R) + H * c * R) (ef : f = A * E + L * c * R - q)
    (ej₀ : j₀ = B + c * β) (eσ : σ = j₀ / c - V)
    (eH₀ : H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q)
    (eEa : Ea = (A + Z) * (N + c * H) - c * A * (B + w))
    (eK₀ : K₀ = A + Z) (eFb : Fb = (c * i * V - d * H * Y) * K₀ + d * B * A * Z)
    (eCb : Cb = c * i * K₀ + d * A * (B + w))
    (eQb : Qb = (H * d * (i + A) * w - l * (i * Y - H * A)) * Cb - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)))
    (hHl : H ≤ l) (hd : 0 ≤ Qb) (hδ : 0 ≤ δ) (hM₀ : 0 < M₀) (h3 : M₀ + t * U ≤ 1 + β)
    (hr : A * (B + w) ≤ i * (A + Z))
    (hb : 0 ≤ A * f - Z * F)
    (h7 : M₀ * (q + H₀ - σ * δ) ≤ A * U * e) :
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) := by
  have V0 : 0 < V := by rw [eV]; positivity
  have d0 : 0 < d := by rw [ed]; linarith
  have B0 : 0 < B := by rw [eB]; positivity
  have U0 : 0 < U := by rw [eU]; positivity
  have k0 : 0 < k := by rw [ek]; positivity
  have x0 : 0 < x := by rw [ex]; positivity
  have t0 : 0 < t := by rw [et]; positivity
  have A0 : 0 < A := by rw [eA]; positivity
  have L0 : 0 < L := by rw [eL]; positivity
  have N0 : 0 < N₀ := by rw [eN₀]; positivity
  have hEa : 0 < Ea := by
    have h : Ea = (A + Z) * (Y + H) + c * (i * (A + Z) - A * (B + w)) := by
      rw [eEa, eN, ek, eU, ei, eB]; ring
    have h1 : 0 ≤ c * (i * (A + Z) - A * (B + w)) := mul_nonneg hc.le (by linarith)
    rw [h]; positivity
  refine ⟨hEa, ?_⟩
  have Lδ : L * δ = Z * D - L * I := by rw [eδ]; field_simp
  have hR : N₀ * R = k * V + d * (x * E + H * p) := by rw [eR]; field_simp
  have xY : x - p = Y := by rw [ex]; ring
  have hD : x - M₀ - p = δ := by rw [ex, eM₀]; ring
  have rb0 : rb x t A L V k H c Z p = N₀ * (A * f - Z * F) := by
    unfold rb
    rw [xY, ← ed, ← eE, ← eN₀, ← hR, ← eN, eF, ef, eq]; ring
  have hcσ : c * σ = B + c * β - c * V := by rw [eσ, ej₀]; field_simp
  have rW0 : rW x t A V k U B β H c Z w M₀ p = c * (H * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F))
      + w * (M₀ * (q + H₀ - σ * δ) - A * U * e)) := by
    unfold rW
    have h1 : c * (t * B * (1 - Y + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * δ
        = c * (q + H₀ - σ * δ) := by rw [← hcσ, eH₀]; ring
    rw [xY, hD, h1, ← eN, ← eEa, ← eE, ← ee]
    have h2 : Ea * q + N * (A * f - Z * F)
        = N * A * (A * E - Z * (Y + H)) + c * t * H * Y * (A * (1 + w) - Z * H) := by
      rw [eF, ef, eq, eEa, eL, eV, eB]; ring
    linear_combination (c * H) * h2
  have hW : 0 ≤ rW x t A V k U B β H c Z w M₀ p := by
    have hYA : Y ≤ A := by
      have : A = Y + p + t * H := by rw [eA, ex]
      have : 0 ≤ t * H := by positivity
      linarith
    refine rW_nonneg U2 N4 L3 L4 (L := L) (D := D) (i := i) hp hM₀ hH hβ hc hc1 hZ hw x0 (by linarith) (by rw [hD]; exact hδ)
      eB ei eU ek eV et eA eL eD ?_ (by linarith) ?_ (by linarith) (by rw [rb0]; positivity)
      (by rw [xY]; exact rD_nonneg hY hYA hH hβ hc hc1 hZ hw eB ei eV eK₀ el ed eFb eCb hHl (by rw [← eQb]; exact hd))
    · rw [eM₀, mul_sub, Lδ, eI, eA, ex]; ring
    · have : i * Z - A * (w - β) = i * (A + Z) - A * (B + w) := by rw [ei]; ring
      rw [this]; linarith
  rw [rW0] at hW
  have h1 := nonneg_of_mul_nonneg_right hW hc
  have h2 : w * (M₀ * (q + H₀ - σ * δ) - A * U * e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have h3 : 0 ≤ H * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F)) := by linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hH
  linarith

end MinimalityExtra.TricappedMiddleRange.CaseThree
