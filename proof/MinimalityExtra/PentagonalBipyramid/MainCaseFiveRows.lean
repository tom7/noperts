module

public import MinimalityExtra.PentagonalBipyramid.MainCaseRows

/-!
# The main case from the shape of the five inequalities

The result of `MainCaseShape`, also where the first view does not have its signs and `y < 1` or `g ≤ 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

set_option maxHeartbeats 1000000

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)

/-- `S2` without `q`, `l`, `sig`, `v` for `y ≤ 1`. -/
theorem narrow {n y beta x r q l sig v J : ℝ} (n0 : 0 < n) (y0 : 0 < y) (y1 : y ≤ 1) (x0 : 0 < x) (r0 : 0 < r) (J0 : 0 ≤ J)
    (e0 : 0 < beta - n - y * r) (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vn : v < n) (q0 : 0 ≤ q) (sig0 : 0 ≤ sig)
    (r2 : J * (y * (beta - n + beta * r) + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l)
      ≤ x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig))) :
    J * y * (1 + r) ≤ x * (1 + beta) * n := by
  have yr : 0 < y * r := mul_pos y0 r0
  have beta0 : 0 < beta := by linarith
  have xa : 0 < x * (1 + beta) := mul_pos x0 (by linarith)
  have d0 : 0 ≤ n - v := by linarith
  have h1 : (beta - n - y * r) - (q + beta * sig) + y * (q - sig) ≤ beta - n - y * r := by
    have := mul_nonneg q0 (sub_nonneg.2 y1)
    have := mul_nonneg (add_pos beta0 y0).le sig0
    linarith
  have h2 : x * (1 + beta) * (n - v) * ((beta - n - y * r) - (q + beta * sig) + y * (q - sig)) ≤ x * (1 + beta) * n * (beta - n - y * r) :=
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg xa.le d0)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) xa.le) e0.le)
  have h3 : y * ((1 + r) * (beta - n - y * r)) ≤ y * (beta - n + beta * r) + v * (beta + y) + (y * ((n - v) + (1 + r)) + v) * l := by
    have g1 := mul_nonneg v0 (add_pos beta0 y0).le
    have g2 := mul_nonneg (add_nonneg (mul_nonneg y0.le (show 0 ≤ (n - v) + (1 + r) by linarith)) v0) l0
    have g3 := mul_nonneg y0.le (mul_nonneg r0.le (show 0 ≤ n + y * (1 + r) by have := mul_pos y0 r0; linarith))
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 J0
  refine le_of_mul_le_mul_right ?_ e0
  linarith

/-- `r < D` in the main case, from its last inequality. -/
theorem r_lt {N : Nums} (L : N.Label) (b1 : 1 ≤ N.b)
    (A2 : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (A4 : N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m))
    (poly : (N.b - N.m - (1 - N.c - N.k) / N.J) * ((1 - N.J) * N.b / N.c) * ((N.a - 1) * ((N.k + N.c * N.s1) / (1 - N.J)) - (N.m - N.b * N.s1)) ≤
        max 1 ((1 - N.J) * N.b / N.c) *
          (N.a * (N.m - N.b * N.s1) * (N.a - 1 - (N.m - N.b * N.s1) - ((N.k + N.c * N.s1) / (1 - N.J) - 1)))) :
    (N.f - N.d * N.s1) / (1 - N.i) - 1 < N.a - 1 - (N.m - N.b * N.s1) := by
  have c0 := L.c0
  have J1 := L.J1
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have i1 : N.i < 1 := L.iJ.trans J1
  have j1 : 0 < 1 - N.i := sub_pos.2 i1
  have k1 : 0 < 1 - N.J := sub_pos.2 J1
  have es := L.es
  have R1 := L.R1
  have mbs := L.mb
  have s10 := L.s10
  have b0 : 0 < N.b := by linarith
  have eR : (N.k + N.c * N.s1) / (1 - N.J) = (N.f - N.d * N.s1) / (1 - N.i) := by
    rw [div_eq_div_iff k1.ne' j1.ne']; linear_combination es
  rw [eR] at poly
  obtain ⟨R, hR⟩ : ∃ R, R = (N.f - N.d * N.s1) / (1 - N.i) := ⟨_, rfl⟩
  rw [← hR] at poly eR ⊢
  have eR' : N.k + N.c * N.s1 = R * (1 - N.J) := (div_eq_iff k1.ne').1 eR
  have R1' : 1 < R := by
    refine lt_of_mul_lt_mul_right ?_ k1.le
    rw [← eR']; linarith
  have n0 : 0 < N.m - N.b * N.s1 := by linarith
  have nb : N.m - N.b * N.s1 < N.a - 1 := by
    -- `D > y r`
    refine lt_of_mul_lt_mul_left (a := N.c) ?_ c0.le
    have h := mul_pos (mul_pos b0 k1) (show 0 < R - 1 by linarith)
    have h2 : N.b * (R * (1 - N.J)) = N.b * (N.k + N.c * N.s1) := by rw [eR']
    linarith
  have de0 : 0 < N.b - N.m - (1 - N.c - N.k) / N.J := by
    have e : N.b - N.m - (1 - N.c - N.k) / N.J = -(1 - N.c - N.k + N.J * (N.m - N.b)) / N.J := by field_simp; ring
    rw [e]; exact div_pos (by linarith) J0
  have y0 : 0 < (1 - N.J) * N.b / N.c := div_pos (mul_pos k1 b0) c0
  have F0 : 0 < (N.a - 1) * R - (N.m - N.b * N.s1) := by
    have := mul_pos (n0.trans nb) (show 0 < R - 1 by linarith)
    linarith
  have h := (mul_pos (mul_pos de0 y0) F0).trans_le poly
  have h1 := pos_of_mul_pos_right h (le_max_of_le_left one_pos.le)
  have a0 : 0 < N.a := by linarith
  have h2 := pos_of_mul_pos_right h1 (mul_pos a0 n0).le
  linarith

/-- The place where the face `A E Q` turns comes before the place where the face `A B P` turns, on the views in the plane of `P C D`. -/
def WallOrder (S : Shape) : Prop :=
  (1 + S.r) * S.x * (S.b - (S.n + S.t)) < S.n * ((S.b - (S.n + S.t)) + (S.n - S.x + S.y * S.r))

/-- The row of the views in the plane of `P C D`, in the letters of the shape. `L` is `p·p / (o·p) - 1`. -/
def WallRow (S : Shape) (q l sig v : ℝ) : Prop :=
  ∃ L, 0 < L ∧ (1 + L) * (1 + q - sig) ≤ (1 + S.beta) * (1 + q - sig) - (S.n - v) * (1 - l) ∧
    (1 + S.beta) * (q + sig * L) + (S.n + S.y * (1 + S.r)) * l ≤ ((1 + S.beta) - (S.n + S.y * (1 + S.r))) * L

set_option maxHeartbeats 2000000 in
-- one long case analysis with many field computations
/-- **From the main case to the shape.** A solid of the main case that is not locally Rupert, with
`r < D`, gives a shape with the
dictionary of `FiveRows` and a solution of the six rows. With the order `WallOrder` this solution has the row `WallRow`, too. -/
theorem shape_of_open_side_row {w : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (Ri : N.Ring w U V) (L : N.Label) (hN : ¬ Loc w) (A : N.AltA)
    (K : 0 < N.K) (km : N.J * N.m < N.k) (fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d)) (Jc : 1 ≤ N.J + N.c) (b1 : 1 ≤ N.b)
    (cj : N.J * N.d < N.c * (1 - N.i)) (ck : 1 < N.c + N.k) (mbw : N.b * N.s0 ≤ N.H + N.m) 
    (rD : (N.f - N.d * N.s1) / (1 - N.i) - 1 < N.a - 1 - (N.m - N.b * N.s1)) :
    ∃ S : Shape, ∃ M : Solution S, (WallOrder S → WallRow S M.q M.l M.sig M.v) ∧ S.b = N.b ∧ S.x = N.b * N.J / N.c ∧ S.y = N.b * (1 - N.J) / N.c ∧ S.t = N.b * N.s1 ∧
      S.r = (N.f - N.d * N.s1) / (1 - N.i) - 1 ∧ S.beta = N.a - 1 ∧ S.n = N.m - N.b * N.s1 ∧ S.p = N.d / (N.b * (1 - N.i)) := by
  have mb : N.m ≤ N.b := not_lt.1 fun q => hN (J_neighbor Ri L q)
  have v1 := L.v1
  have c0 := L.c0
  have d0 := L.d0
  have i0 := L.i0
  have iJ := L.iJ
  have J1 := L.J1
  have e1 := L.e1
  have e2 := L.e2
  have es := L.es
  have s10 := L.s10
  have s01 := L.s01
  have R1 := L.R1
  have mbs := L.mb
  have di := L.di
  have L0 := L.L0
  obtain ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := N
  obtain ⟨A1, A2, A3, A4⟩ := id A
  have wl' : b * (J + c + k - 1) < c * (a - 1 + b - m) := A4
  simp only [Nums.K] at *
  have wl : b * s0 ≤ H + m := mbw
  have J0 : 0 < J := i0.trans iJ
  -- `b = 1` and `J + c = 1` together contradict the first inequality of the alternative
  have two : 2 < b + J + c := by
    by_contra! h
    have e1' : b = 1 := by linarith
    have e2' : J + c = 1 := by linarith
    have e3 : (1 - b) * k + m * (1 - J - c) = 0 := by rw [e1', show (1 : ℝ) - J - c = 0 by linarith]; ring
    linarith
  have i1 : i < 1 := iJ.trans J1
  have j1 : 0 < 1 - i := sub_pos.2 i1
  have b0 : 0 < b := by linarith
  have H1lt : H < 1 := by
    have h := L.H1
    exact h
  obtain ⟨R, hRdef⟩ : ∃ R, R = (f - d * s1) / (1 - i) := ⟨_, rfl⟩
  have hR : (1 - i) * R = f - d * s1 := by rw [hRdef, mul_div_cancel₀ _ j1.ne']
  obtain ⟨x, hx⟩ : ∃ x, x = b * J / c := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b * (1 - J) / c := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = b * s1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = R - 1 := ⟨_, rfl⟩
  obtain ⟨beta, hbeta⟩ : ∃ beta, beta = a - 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = m - b * s1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = d / (b * (1 - i)) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = i / (1 - i) := ⟨_, rfl⟩
  have pb : p * (b * (1 - i)) = d := by rw [hp, div_mul_cancel₀ _ (mul_pos b0 j1).ne']
  have ji : j * (1 - i) = i := by rw [hj, div_mul_cancel₀ _ j1.ne']
  have xc : x * c = b * J := by rw [hx, div_mul_cancel₀ _ c0.ne']
  have yc : y * c = b * (1 - J) := by rw [hy, div_mul_cancel₀ _ c0.ne']
  have x0 : 0 < x := hx ▸ div_pos (mul_pos b0 J0) c0
  have y0 : 0 < y := hy ▸ div_pos (mul_pos b0 (sub_pos.2 J1)) c0
  have t0 : 0 < t := ht ▸ mul_pos b0 s10
  have p0 : 0 < p := hp ▸ div_pos d0 (mul_pos b0 j1)
  have j0 : 0 < j := hj ▸ div_pos i0 j1
  have n0 : 0 < n := by rw [hn]; linarith
  have eR : (1 - J) * R = c * s1 + k := by
    have h : (1 - i) * ((1 - J) * R - (c * s1 + k)) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j1.ne')
  have R1' : 1 < R := by
    have : (1 - J) * 1 < (1 - J) * R := by linarith
    exact lt_of_mul_lt_mul_left this (sub_pos.2 J1).le
  have R0 : 0 < R := by linarith
  have r0 : 0 < r := by linarith
  have yR : y * R * c = b * (c * s1 + k) := by
    have : y * R * c = (y * c) * R := by ring
    rw [this, yc, mul_assoc, eR]
  have e0 : 0 < beta - n - y * r := by
    have h : (beta - n - y * r) * c = c * (a - 1 - m) - b * (J + k - 1) := by
      have h1 : (beta - n - y * r) * c = (beta - n) * c - y * R * c + y * c := by rw [hr]; ring
      rw [h1, yR, yc, hbeta, hn]; ring
    exact pos_of_mul_pos_left (show 0 < (beta - n - y * r) * c by rw [h]; linarith) c0.le
  have nb : n < beta := by have := mul_pos y0 r0; linarith
  have beta0 : 0 < beta := n0.trans nb
  have H1' : x * (n + t) + t < y * (1 + r) := by
    have h : (y * (1 + r) - x * (n + t) - t) * c = b * (k - J * m) := by
      have h1 : (y * (1 + r) - x * (n + t) - t) * c = y * R * c - (x * c) * (n + t) - t * c := by rw [hr]; ring
      rw [h1, yR, xc, hn, ht]; ring
    have := pos_of_mul_pos_left (show 0 < (y * (1 + r) - x * (n + t) - t) * c by rw [h]; exact mul_pos b0 (sub_pos.2 km)) c0.le
    linarith
  have pbeta : p * beta < 1 := by
    refine lt_of_mul_lt_mul_right ?_ (mul_pos b0 j1).le
    have : p * beta * (b * (1 - i)) = beta * d := by rw [← pb]; ring
    rw [this, hbeta]; linarith
  have Rpn : p * n < 1 + r := by
    have e : 1 + r = R := by rw [hr]; ring
    rw [e]
    refine lt_of_mul_lt_mul_right ?_ (mul_pos b0 j1).le
    have e3 : p * n * (b * (1 - i)) = n * d := by rw [← pb]; ring
    have e4 : R * (b * (1 - i)) = b * (f - d * s1) := by rw [← hR]; ring
    rw [e3, e4, hn]; linarith
  have yb : y ≤ b := by
    refine le_of_mul_le_mul_right ?_ c0
    rw [yc]; exact mul_le_mul_of_nonneg_left (by linarith) b0.le
  have B0 : 0 ≤ b - (n + t) := by rw [hn, ht]; linarith
  have pj : p < j := by
    refine lt_of_mul_lt_mul_right ?_ (mul_pos b0 j1).le
    have : j * (b * (1 - i)) = i * b := by rw [show j * (b * (1 - i)) = (j * (1 - i)) * b by ring, ji]
    rw [pb, this]; exact di
  have jx : j * y < x := by
    refine lt_of_mul_lt_mul_right ?_ (mul_pos c0 j1).le
    have e3 : j * y * (c * (1 - i)) = (j * (1 - i)) * (y * c) := by ring
    have e4 : x * (c * (1 - i)) = (x * c) * (1 - i) := by ring
    rw [e3, e4, ji, yc, xc]
    have := mul_lt_mul_of_pos_left iJ b0
    linarith
  -- the short edge
  have H2 : t ≤ p * n := by
    have h : b ^ 2 * s1 * (1 - i) ≤ d * (m - b * s1) := by
      refine not_lt.1 fun test => hN ?_
      refine bipyramidWithASharperShortEdgeTestIsLocallyRupert w U V a b m i d f J c k s1 R Ri.a0 Ri.a1 Ri.a2 Ri.a3 Ri.a4 Ri.b0 Ri.b1
        Ri.b2 Ri.b3 Ri.b4 Ri.hm Ri.hA Ri.hB c0 d0 iJ J1 es s10 mbs (by linarith) hR ?_ (Or.inl ⟨by linarith, by linarith, H, s0, e1, e2, A3⟩) test
      have h := mul_lt_mul_of_pos_right e0 c0
      have h1 : (beta - n - y * r) * c = c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) := by
        rw [show (beta - n - y * r) * c = c * (beta - n) - (y * c) * r by ring, yc, hbeta, hn, hr]
      linarith
    refine le_of_mul_le_mul_right ?_ (mul_pos b0 j1)
    have e3 : p * n * (b * (1 - i)) = d * n := by rw [← pb]; ring
    have e4 : t * (b * (1 - i)) = b ^ 2 * s1 * (1 - i) := by rw [ht]; ring
    rw [e3, e4, hn]; exact h
  -- the stopped wall
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = b * (s0 - s1) := ⟨_, rfl⟩
  have z00 : 0 < z0 := hz0 ▸ mul_pos b0 (sub_pos.2 s01)
  have bs0 : b * s0 = t + z0 := by rw [hz0, ht]; ring
  have Hx : H * x = x - z0 - y * r := by
    refine mul_right_cancel₀ c0.ne' ?_
    have h1 : (x - z0 - y * r) * c = x * c - z0 * c - y * R * c + y * c := by rw [hr]; ring
    rw [h1, yR, xc, yc, show H * x * c = H * (x * c) by ring, xc, hz0]
    linear_combination b * e1
  have jH : j * (1 - H) = r - p * z0 := by
    refine mul_right_cancel₀ j1.ne' ?_
    have h1 : (r - p * z0) * (1 - i) = (1 - i) * R - (1 - i) - p * (b * (1 - i)) * (s0 - s1) := by rw [hr, hz0]; ring
    rw [h1, hR, pb, show j * (1 - H) * (1 - i) = (j * (1 - i)) * (1 - H) by ring, ji]
    linear_combination -e2
  have zz : z0 * (j + p * x) = r * (x - j * y) := by
    have h : j * (z0 + y * r) = x * (r - p * z0) := by
      rw [← jH]; linear_combination j * Hx
    linear_combination h
  have zd : zed x y p r j = z0 := by
    have : 0 < j + p * x := add_pos j0 (mul_pos p0 x0)
    rw [zed, div_eq_iff this.ne', zz]
  have ht' : height n y x p r j = H + m - b * s0 := by
    have e : (z0 + y * r) / x = 1 - H := by
      rw [div_eq_iff x0.ne']; linear_combination Hx
    rw [height, zd, e, bs0, hn, ← ht]; ring
  obtain ⟨S, hS⟩ : ∃ S, S = H + m - b * s0 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; linarith
  have nz : n - z0 = m - b * s0 := by rw [hn, bs0, ← ht]; ring
  have xS : x * S = (1 + x) * (n - z0) - (n - x + y * r) := by
    have e : S = H + (n - z0) := by rw [hS, nz]; ring
    rw [e]; linear_combination Hx
  -- the first view
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = x + y := ⟨_, rfl⟩
  have Xs0 : 0 < Xs := hXs ▸ add_pos x0 y0
  have cX : c * Xs = b := by rw [hXs]; linear_combination xc + yc
  have JX : J * Xs = x := by
    refine mul_left_cancel₀ c0.ne' ?_
    linear_combination J * cX - xc
  have kX : k * Xs = y * R - t := by
    refine mul_left_cancel₀ c0.ne' ?_
    rw [ht]; linear_combination k * cX - yR
  have Bg : (c + k - 1) * Xs = (b - (n + t)) + (n - x + y * r) := by
    have h : (c + k - 1) * Xs = c * Xs + k * Xs - Xs := by ring
    rw [h, cX, kX, hXs, hr]; ring
  have Bg0 : 0 < (b - (n + t)) + (n - x + y * r) := Bg ▸ mul_pos (by linarith) Xs0
  have em0 : m = n + t := by rw [hn, ht]; ring
  have h00 : 0 < n - x + y * r → 0 < n - z0 := fun g0 => by
    have : 0 < (1 + x) * (n - z0) := by have := mul_nonneg x0.le S0; linarith
    exact pos_of_mul_pos_right this (by linarith)
  -- the stopped wall, if its test fails at the near height when it fails at the far one
  have H3of : (0 < n - x + y * r → 0 < n - z0) → (n - x + y * r ≤ 0 → 0 < S →
        (1 + p) * S * (n * (beta - x) - beta * (n - x + y * r)) ≤
          ((1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y)) * max ((1 + beta) * n) (S * beta) →
        (1 + p) * S * (max 0 (n - z0) * (beta - x) - beta * (n - x + y * r)) ≤
          ((1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y)) * max ((1 + beta) * max 0 (n - z0)) (S * beta)) →
      (1 + p) * height n y x p r j * (max 0 (n - zed x y p r j) * (beta - x) - beta * (n - x + y * r))
      ≤ ((1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y))
        * max ((1 + beta) * max 0 (n - zed x y p r j)) (height n y x p r j * beta) := by
    intro h00 near
    rw [zd, ht', ← hS]
    obtain ⟨Br, hBr⟩ : ∃ Br, Br = (1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y) := ⟨_, rfl⟩
    rw [← hBr] at near ⊢
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = b ^ 2 * (1 - i) / Xs := ⟨_, rfl⟩
    have lam0 : 0 < lam := hlam ▸ div_pos (mul_pos (pow_pos b0 2) j1) Xs0
    have ec : c = b / Xs := by rw [eq_div_iff Xs0.ne', cX]
    have eJ : J = x / Xs := by rw [eq_div_iff Xs0.ne', JX]
    have ek : k = (y * R - t) / Xs := by rw [eq_div_iff Xs0.ne', kX]
    have ed : d = p * (b * (1 - i)) := pb.symm
    have em : m = n + t := by rw [hn, ht]; ring
    have ea : a = beta + 1 := by rw [hbeta]; ring
    have eR2 : R = r + 1 := by rw [hr]; ring
    have eK : ((c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * (b * (1 - i) + d)) * b = lam * Br := by
      rw [← ht, hlam, hBr, ec, eJ, ed, em, ea, eR2, hXs]
      have : x + y ≠ 0 := hXs ▸ Xs0.ne'
      field_simp; ring
    have eRt : ∀ h : ℝ, (b * (1 - i) + d) * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h)
        = lam * ((1 + p) * (h * (beta - x) - beta * (n - x + y * r))) := by
      intro h
      rw [hlam, ec, eJ, ek, ed, em, ea, eR2, hXs]
      have : x + y ≠ 0 := hXs ▸ Xs0.ne'
      field_simp; ring
    have both : ∀ h : ℝ, Br * max ((1 + beta) * h) (S * beta) < (1 + p) * S * (h * (beta - x) - beta * (n - x + y * r)) →
        ((c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * (b * (1 - i) + d)) * b * max (a * h) ((H + m - b * s0) * (a - 1)) <
          (b * (1 - i) + d) * (H + m - b * s0) * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h) := by
      intro h q
      have e3 : (b * (1 - i) + d) * S * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h)
          = lam * ((1 + p) * S * (h * (beta - x) - beta * (n - x + y * r))) := by
        rw [mul_right_comm, eRt h]; ring
      have ea1 : a - 1 = beta := hbeta.symm
      have ea2 : a = 1 + beta := by rw [hbeta]; ring
      rw [← hS, e3, eK, ea1, ea2, mul_assoc]
      exact mul_lt_mul_of_pos_left q lam0
    have stop : (∀ h : ℝ, h = max 0 (m - b * s0) ∨ h = m - b * s1 →
        ((c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * (b * (1 - i) + d)) * b * max (a * h) ((H + m - b * s0) * (a - 1)) <
          (b * (1 - i) + d) * (H + m - b * s0) * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h)) → False := by
      intro pos
      refine hN fun Am => ?_
      by_cases hL : IsLocallyRupert (Finset.univ.image fun q => Am (w q))
      · exact hL
      have W : StoppedWall.Ring w U V a b m i d f J c k := ⟨Ri.a0, Ri.a1, Ri.a2, Ri.a3, Ri.a4, Ri.b0, Ri.b1, Ri.b2, Ri.b3, Ri.b4,
        Ri.hm, Ri.hA, Ri.hB, c0, d0, iJ, J1⟩
      have La : 0 < (1 - J) * f - (1 - i) * k := by
        rw [← es]; exact mul_pos s10 (add_pos (mul_pos c0 j1) (mul_pos d0 (sub_pos.2 J1)))
      have K0 : 0 < b * (1 - i) - d * (a - 1) := by linarith
      have Im : 1 - c - k + J * m < J * b := by linarith
      have fr : b * (J + c + k - 1) ≤ c * (a - 1 + b - m) := wl'.le
      have eqrow : b * s0 = H + m → 0 ≤ ⟪StoppedWall.wv (fun j => Am (w j)) b (-m), Am (w 0) - Am (w 6)⟫ :=
        fun _ => rim_row (W.map Am) hL es hR e1 e2 R1' ck mbs mb A1 wl fr
      have neg : c * (1 - i) < d * J →
          J * max 0 (a - (H + m - b * s0)) * (R - H + b * (s0 - s1)) * ((a - 1) * (b * (1 - i) + d)) <
            a * (b * J + c) * ((1 - i) * ((a - 1) * R - m + b * s1)) := fun c' => absurd c' (not_lt.2 (by linarith only [cj]))
      have le := StoppedWallShape.margin (W.map Am) e1 es mbs K0 wl wl' hR (fun _ => pos) neg
      exact StoppedWall.solid (W.map Am) ⟨e1, e2, es, La, mbs, v1, b1, Jc, K0⟩ wl eqrow km fd Im wl' two le
    rcases eq_or_lt_of_le S0 with Se | S0
    · rw [← Se]
      simp only [mul_zero, zero_mul]
      rcases lt_or_ge 0 (n - z0) with hz | hz
      swap
      · rw [max_eq_left hz]; simp
      have mx : 0 < max ((1 + beta) * (n - z0)) 0 := lt_max_of_lt_left (mul_pos (by linarith) hz)
      rw [max_eq_right hz.le]
      refine mul_nonneg (not_lt.1 fun Br0 => stop fun h hh => ?_) mx.le
      have h0 : 0 < h := by
        rcases hh with hh | hh
        · rw [hh, ← nz, max_eq_right hz.le]; exact hz
        · rw [hh, ← hn]; exact n0
      have z1 : H + m - b * s0 = 0 := by rw [← hS]; exact Se.symm
      rw [eK, z1]
      simp only [zero_mul, mul_zero]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg lam0 Br0) (lt_max_of_lt_left (mul_pos (by linarith) h0))
    by_contra! pass
    have passn : Br * max ((1 + beta) * n) (S * beta) < (1 + p) * S * (n * (beta - x) - beta * (n - x + y * r)) := by
      refine not_le.1 fun fail => not_le.2 pass ?_
      rcases le_or_gt (n - x + y * r) 0 with g0 | g0
      · exact near g0 S0 fail
      · rw [max_eq_right (h00 g0).le]
        refine endpoint (x := x) S0 p0 beta0 g0 x0 (by linarith) (h00 g0) (by linarith) ?_ fail
        linear_combination -beta * xS
    refine stop fun h hh => ?_
    apply both
    rcases hh with hh | hh
    · rw [hh, ← nz]; exact pass
    · rw [hh, ← hn]; exact passn
  have wall : 0 ≤ height n y x p r j := by rw [ht', ← hS]; exact S0
  -- the criterion
  obtain ⟨ell, hell⟩ : ∃ ell, ell = (b - m) * J / (c + k - 1) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - c - k) / J := ⟨_, rfl⟩
  obtain ⟨ep, hep⟩ : ∃ ep, ep = (c * (a - 1 - m) - b * (J + k - 1)) / b := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (J * b + c) / b := ⟨_, rfl⟩
  obtain ⟨kap, hkap⟩ : ∃ kap, kap = (k * b + m * c) / b := ⟨_, rfl⟩
  obtain ⟨de, hde⟩ : ∃ de, de = b - m - I := ⟨_, rfl⟩
  have ell' : ell * (c + k - 1) = (b - m) * J := by rw [hell, div_mul_cancel₀ _ (by linarith : c + k - 1 ≠ 0)]
  have I' : I * J = 1 - c - k := by rw [hI, div_mul_cancel₀ _ J0.ne']
  have ep' : ep * b = c * (a - 1 - m) - b * (J + k - 1) := by rw [hep, div_mul_cancel₀ _ b0.ne']
  have lam' : lam * b = J * b + c := by rw [hlam, div_mul_cancel₀ _ b0.ne']
  have kap' : kap * b = k * b + m * c := by rw [hkap, div_mul_cancel₀ _ b0.ne']
  have I0 : I < 0 := hI ▸ div_neg_of_neg_of_pos (by linarith) J0
  have q2 : k * (1 - b) + (1 - J - c) * (b - I) < 0 := by
    have bI : 0 < b - I := by linarith
    have h1 : (1 - J - c) * (b - I) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) bI.le
    have k0 : 0 < k := (mul_nonneg J0.le (show 0 ≤ m by have := mul_pos b0 s10; linarith)).trans_lt km
    rcases lt_or_eq_of_le b1 with h | h
    · have := mul_neg_of_pos_of_neg k0 (show 1 - b < 0 by linarith)
      linarith
    · have := mul_neg_of_neg_of_pos (show 1 - J - c < 0 by linarith) bI
      have e : k * (1 - b) = 0 := by rw [← h]; ring
      linarith
  have ep0 : 0 < ep := by
    rw [hep]; exact div_pos (by linarith) b0
  have FV : FirstView ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ → R * ell + b * s1 < m := fun F1 => by rw [hRdef, hell]; exact F1
  have kap0 : 0 < kap := by
    have k0 : 0 < k := (mul_nonneg J0.le (show 0 ≤ m by have := mul_pos b0 s10; linarith)).trans_lt km
    rw [hkap]
    exact div_pos (add_pos (mul_pos k0 b0) (mul_pos (by have := mul_pos b0 s10; linarith) c0)) b0
  by_contra hno
  refine hN fun Am => ?_
  have W : StoppedWall.Ring w U V a b m i d f J c k := ⟨Ri.a0, Ri.a1, Ri.a2, Ri.a3, Ri.a4, Ri.b0, Ri.b1, Ri.b2, Ri.b3, Ri.b4,
    Ri.hm, Ri.hA, Ri.hB, c0, d0, iJ, J1⟩
  refine OutlinesAndShortEdge.rupert (W.map Am) es hR e1 e2 ell' I' ep' lam' kap' hde pb s10 (by linarith) ck mb
    (FirstView ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩) FV mbs kap0 (by linarith) q2 wl ep0 (by rw [← ht]; linarith) km Jc
    (by have := mul_le_mul_of_nonneg_right b1 J0.le; linarith) fd ?_
  intro q l sig v X W hW q0 sig0 _ l0 _ v0 _ vn hX r1 r2 r3 r4 _ r6 r7 r8
  apply hno
  have rows : v < n ∧ l < 1 ∧
      (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r ∧
      (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
        ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)))
          + (y - 1) * ((1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * q - l)
          - (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (beta + y) * sig) ∧
      (1 - l) * (n - v) ≤ (1 + beta) * x * (b - (n + t)) / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (1 + q - sig) ∧
      (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
        ≤ (1 + beta) * (n - v) * (q + beta * sig) ∧
      t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
        ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) ∧
      x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig)
        ≤ (y * (1 + r) - x * (n + t) - t) * l
          + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t) ∧
      0 < (1 + x) * (b - (n + t)) + (n - x + y * r) := by
    by_cases hv : FirstView ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩
    · exact rows_of_criterion (p := p) n0 y0 beta0 t0 p0 b1 x0 yb H2 Rpn H1' hx hy ht hr hbeta hn c0 i1
        ck es hR ell' I' ep' lam' kap' hde hW l0 v0 vn hX r1 r2 (r3 hv) r4 r6 (r7 hv)
    obtain ⟨vn', l1, S1, S2, S4, S6, Jb0⟩ := rows_open (p := p) n0 y0 beta0 t0 p0 b1 x0 yb H2 Rpn H1' hx hy ht hr hbeta hn c0 i1
      es hR I' ep' lam' kap' hde hW l0 v0 vn hX r1 r2 r4 r6
    have nF : n * ((b - (n + t)) + (n - x + y * r)) ≤ (1 + r) * x * (b - (n + t)) := by
      have e1r : 1 + r = R := by rw [hr]; ring
      have e : (b - m) * J / (c + k - 1) = (b - (n + t)) * x / ((b - (n + t)) + (n - x + y * r)) := by
        rw [div_eq_div_iff (by linarith : c + k - 1 ≠ 0) Bg0.ne', ← Bg, ← JX, em0]; ring
      have h : n ≤ R * ((b - (n + t)) * x / ((b - (n + t)) + (n - x + y * r))) := by
        refine not_lt.1 fun h => hv ?_
        show (f - d * s1) / (1 - i) * ((b - m) * J / (c + k - 1)) + b * s1 < m
        rw [← hRdef, e]; linarith
      rw [mul_div_assoc', le_div_iff₀ Bg0] at h
      rw [e1r]; linarith
    have rD' : r < beta - n := by rw [hr, hbeta, hn, hRdef]; exact rD
    have P := rows_side (l := l) (v := v) (q := q) (sig := sig) n0 y0 x0 t0 r0 b1 B0 Jb0 nF rD' e0 H1' l0 v0 vn' q0 sig0 S1 S2 S4
    exact ⟨vn', l1, S1, S2, P.1, S4, S6, P.2, Jb0⟩
  obtain ⟨vn', l1, S1, S2, S3, S4, S6, S9, Jb0⟩ := rows
  -- the short edge and the bounds for `b`
  have F0 : 0 < beta - n + beta * r := by have := mul_pos beta0 r0; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = (1 + r) * (beta + l) - (n - v) * (1 - l) := ⟨_, rfl⟩
  have r16 : t * (n + t) * (E - p * v * (beta + l)) ≤ (1 + r - t) * (t + v) * (p * b * ((n - v) * (1 - l)) - E - p * t * (beta + l)) := by
    refine sixteen (W := (n - v) * (1 - l)) hE ?_
    rw [mul_comm (n - v)]; exact S6
  have r17 := seventeen (m := n + t) (d := n - v) (s := t + v) (F := beta - n + beta * r) rfl rfl rfl rfl
    (show E = beta - n + beta * r + v + (1 + r + (n - v)) * l by rw [hE]; ring) t0 n0 p0 b0 v0 vn' l0 F0 (by linarith) beta0 H2 Rpn
    pbeta r16
  obtain ⟨Jb, hJb⟩ : ∃ Jb, Jb = (1 + x) * (b - (n + t)) + (n - x + y * r) := ⟨_, rfl⟩
  have S2' := S2
  rw [← hJb] at S2' Jb0
  obtain ⟨-, r2', -⟩ := solved Jb0 S1 S2' S4
  have wideRow : 1 ≤ y → (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t)
      + x * y * (y - 1) * (1 + r + n) ≤ x * (1 + beta) * n * (n + y) := fun y1 =>
    row_wide n0 y1 x0 r0 yb hJb e0 H1' l0 v0 vn' sig0 r2' S9
  have small : y ≤ 1 → b < 1 + beta := fun y1 => by
    refine b_lt n0 y0 x0 t0 r0 nb yb H1' hJb ?_
    exact narrow n0 y0 y1 x0 r0 Jb0.le e0 l0 v0 vn' q0 sig0 r2'
  have pT : 0 < p * (1 + x) := mul_pos p0 (by linarith)
  have z0r : z0 ≤ r * (x - p * y) / (p * (1 + x)) := by
    have zj : 0 < j + p * x := add_pos j0 (mul_pos p0 x0)
    rw [le_div_iff₀ pT]
    refine le_of_mul_le_mul_right ?_ zj
    have e3 : z0 * (p * (1 + x)) * (j + p * x) = r * (x - j * y) * (p * (1 + x)) := by rw [← zz]; ring
    have := mul_pos (mul_pos (mul_pos r0 x0) (sub_pos.2 pj)) (add_pos one_pos (mul_pos p0 y0))
    rw [e3]; linarith
  have H3 := H3of h00 fun g0 S0 fail => by
    have hb : b < 1 + beta ∨ 1 ≤ y ∧ (1 + x) * y * (1 + r + n) * (b - y) + (n + y * (1 + r)) * (y * (1 + r) - x * (n + t) - t)
        + x * y * (y - 1) * (1 + r + n) ≤ x * (1 + beta) * n * (n + y) := by
      rcases le_total y 1 with y1 | y1
      · exact Or.inl (small y1)
      · exact Or.inr ⟨y1, wideRow y1⟩
    have b2 : b < 2 + beta := by
      rcases hb with h | ⟨y1, h⟩
      · linarith
      · exact b_lt_wide n0 y1 x0 t0 r0 yb beta0 H1' (by have := mul_pos y0 r0; linarith) h
    exact near_fails n0 y0 x0 t0 p0 r0 yb rfl g0 rfl e0 H1' rfl S0 xS ((le_div_iff₀ pT).1 z0r) r17.2.1 b2 hb
      (max_le n0.le (by linarith)) fail
  rw [hJb] at Jb0
  have H4 : 1 < y → FarCutFails n y beta b x t p r := by
    intro y1
    by_contra far
    have xm : x * m < y * (1 + r) := by
      have e : m = n + t := by rw [hn, ht]; ring
      rw [e]; linarith
    have far' := beyond (J := (1 + x) * (b - (n + t)) + (n - x + y * r)) (B := b - (n + t)) (g := n - x + y * r) n0 y1.le x0 r0.le e0
      (by have := mul_pos x0 t0; linarith) Jb0 B0 rfl rfl sig0 v0 vn' l0 S1 S2 S3
    -- the stopped wall gives `U > a p x`
    have h20 : beta * ((1 + x) * (p * (beta - n) + r) / (1 + p)) ≤ (beta - n + z0) * (beta - x) := by
      have P0 : 0 < 1 + p := by linarith
      have D0 : 0 < beta - n := by linarith
      refine twentyA (n := n) (x := x) (a := 1 + beta) (g := n - x + y * r) (e := beta - n - y * r) (S := S) (h := max 0 (n - z0))
        (f0 := beta - n - y * r - (1 + x) * (p * (beta - n) + r) / (1 + p)) rfl rfl rfl (by ring) xS rfl S0 x0 beta0
        (div_nonneg (mul_nonneg (by linarith) (add_nonneg (mul_pos p0 D0).le r0.le)) P0.le) rfl ?_ ?_
      · rw [zd, ht', ← hS] at H3
        have e3 : (1 - p * x) * (beta - n - r) - r * (1 + p) * (x + y)
            = (1 + p) * (beta - n - y * r - (1 + x) * (p * (beta - n) + r) / (1 + p)) := by field_simp; ring
        rw [e3, mul_assoc, mul_assoc] at H3
        exact le_of_mul_le_mul_left H3 P0
      · intro h0 S1
        have nz' : n ≤ z0 := by
          have := le_max_right 0 (n - z0)
          linarith
        have zlt : z0 < r * (x - p * y) / (p * (1 + x)) := by
          have zj : 0 < j + p * x := add_pos j0 (mul_pos p0 x0)
          rw [lt_div_iff₀ pT]
          refine lt_of_mul_lt_mul_right ?_ zj.le
          have e3 : z0 * (p * (1 + x)) * (j + p * x) = r * (x - j * y) * (p * (1 + x)) := by rw [← zz]; ring
          have := mul_pos (mul_pos (mul_pos r0 x0) (sub_pos.2 pj)) (add_pos one_pos (mul_pos p0 y0))
          rw [e3]; linarith
        refine twentyB (n := n) (y := y) (beta := beta) (b := b) (x := x) (p := p) (r := r) (a := 1 + beta) (g := n - x + y * r)
          (F := beta - n + beta * r) (D := beta - n) (z := z0) rfl rfl rfl rfl n0 y0 x0 p0 r0 b0.le (by linarith) nz'
          (by rw [S1, mul_zero] at xS; linarith) zlt r17.2.1 (fun h => absurd h (not_le.2 y1)) (fun _ => ?_)
          (by have := mul_pos x0 t0; linarith)
        have h := wideRow y1.le
        have h1 := mul_nonneg (add_pos n0 (mul_pos y0 (show 0 < 1 + r by linarith))).le (show 0 ≤ y * (1 + r) - x * (n + t) - t by linarith)
        have h2 := mul_nonneg (mul_nonneg (mul_pos x0 y0).le (sub_nonneg.2 y1.le)) (show 0 ≤ 1 + r + n by linarith)
        have h3 := mul_nonneg (mul_nonneg (mul_nonneg x0.le (show 0 ≤ 1 + beta by linarith)) n0.le) r0.le
        linarith
    have pz : p * z0 < r := by
      have zj : 0 < j + p * x := add_pos j0 (mul_pos p0 x0)
      refine lt_of_mul_lt_mul_right ?_ zj.le
      have e3 : p * z0 * (j + p * x) = p * (r * (x - j * y)) := by rw [← zz]; ring
      have := mul_pos (mul_pos r0 j0) (add_pos one_pos (mul_pos p0 y0))
      rw [e3]; linarith
    have U22 : (1 + beta) * p * x < beta - x := twentyTwo rfl rfl x0 p0 r0 (by linarith) z00 pz beta0 h20
    obtain ⟨P1, P2, P3⟩ := sides (m := m) n0 x0 t0 p0 r0 j0 y0 (show m = n + t by rw [hn, ht]; ring) mb nb pbeta H2 xm jx U22
      far' r17.2.1
    -- the far view
    have e1r : 1 + r = R := by rw [hr]; ring
    have pb1 : 0 < 1 + p * b := by have := mul_pos p0 b0; linarith
    obtain ⟨Fq, hFq⟩ : ∃ Fq, Fq = (R + p * t) / (1 + p * b) := ⟨_, rfl⟩
    have Rpn' : p * n < R := by linarith
    obtain ⟨Gq, hGq⟩ : ∃ Gq, Gq = (1 - p * beta) / (R - p * n) := ⟨_, rfl⟩
    have G0 : 0 < Gq := hGq ▸ div_pos (by linarith) (by linarith)
    have G1 : Gq < 1 := by
      rw [hGq, div_lt_one (by linarith)]
      have := mul_pos p0 (show 0 < beta - n by linarith)
      linarith
    have t1 : t < 1 := H2.trans_lt ((mul_le_mul_of_nonneg_left nb.le p0.le).trans_lt pbeta)
    have am : m < a := by
      have e : m = n + t := by rw [hn, ht]; ring
      linarith
    have b1' : 1 < b := y1.trans_le yb
    have yRt : 0 < y * R - t := by
      have h1 : 0 < x * (n + t) := mul_pos x0 (by linarith)
      rw [← e1r]; linarith
    have tb : t < b := by linarith
    have L1' : (R - t) * (b - y) < (b - 1) * (y * R - t) := by
      have : 0 < (y - 1) * (R * b - t) := by
        have h1 := mul_le_mul_of_nonneg_right R1'.le b0.le
        exact mul_pos (by linarith) (by linarith)
      linarith
    have L2' : (H - t - z0) * (b - y) < (b - 1) * (y * R - t) :=
      (mul_le_mul_of_nonneg_right (show H - t - z0 ≤ R - t by linarith) (sub_nonneg.2 yb)).trans_lt L1'
    have nI : ¬ (1 - p * beta) * ((b - 1) * (y * (1 + r) - t) + (n + t) * (b - y)) ≤ (1 + beta) * ((1 + r) - p * n) * (b - y) :=
      fun h => far (Or.inl h)
    have nII : 0 < (b - 1) * (y * (1 + r) - t) + (2 * (n + t) - (1 + beta)) * (b - y) →
        ¬ (p * (1 + x) * ((1 + r) + p * t - (1 + p * b) * t) - (1 + p * b) * r * (x - p * y))
            * ((b - 1) * (y * (1 + r) - t) + (2 * (n + t) - (1 + beta)) * (b - y))
          ≤ p * (1 + x) * (1 + p * b) * (n + t) * ((1 + beta) - (n + t)) * (b - y) :=
      fun Jw h => far (Or.inr ⟨Jw, h⟩)
    rw [not_le] at nI
    have nI' : a * (b - y) < Gq * ((b - 1) * (y * R - t) + m * (b - y)) := by
      rw [hGq, div_mul_eq_mul_div, lt_div_iff₀ (by linarith), ← e1r]
      have e : m = n + t := by rw [hn, ht]; ring
      have ea : a = 1 + beta := by rw [hbeta]; ring
      rw [e, ea]; linarith
    obtain ⟨rho, hrho⟩ : ∃ rho, rho = r * (x - p * y) / (p * (1 + x)) := ⟨_, rfl⟩
    have z0r : z0 ≤ rho := by rw [hrho]; exact z0r
    have nII' : 0 < (b - 1) * (y * R - t) + (2 * m - a) * (b - y) →
        m * (a - m) * (b - y) < (Fq - t - rho) * ((b - 1) * (y * R - t) + (2 * m - a) * (b - y)) := by
      intro Jw
      have e : m = n + t := by rw [hn, ht]; ring
      have ea : a = 1 + beta := by rw [hbeta]; ring
      have h := not_le.1 (nII (by rw [e1r, ← e, ← ea]; exact Jw))
      rw [e1r, ← e, ← ea] at h
      have e3 : (Fq - t - rho) * (p * (1 + x) * (1 + p * b)) = p * (1 + x) * (R + p * t - (1 + p * b) * t) - (1 + p * b) * r * (x - p * y) := by
        rw [hFq, hrho]; field_simp
      refine lt_of_mul_lt_mul_right ?_ (mul_pos pT pb1).le
      rw [mul_right_comm (Fq - t - rho), e3]
      linarith
    obtain ⟨z, z1, z2, z3, z4, z5, z6⟩ := choose (H := H) (mul_pos (by linarith : 0 < b - 1) yRt) (sub_nonneg.2 yb) (show 0 < m by rw [show m = n + t by rw [hn, ht]; ring]; linarith) G0 G1 am L1' L2'
      nI' z0r nII'
    have ea : a - 1 = beta := hbeta.symm
    have Kc : b * (J + k - 1) < c * (a - 1 - m) := by
      have := mul_pos ep0 b0
      linarith
    have P1' : (1 - i) * m < (a - 1) * f := by
      have ef : f = (1 - i) * (R + p * t) := by rw [ht]; linear_combination -hR - s1 * pb
      have e : m = n + t := by rw [hn, ht]; ring
      rw [e1r] at P1
      have := mul_lt_mul_of_pos_left P1 j1
      rw [ea, ef, e]; linarith
    have P2' : 1 - f < i * (a - m) := by
      have ef : f = (1 - i) * (1 + r + p * t) := by rw [ht, e1r]; linear_combination -hR - s1 * pb
      have h := mul_lt_mul_of_pos_left P2 j1
      rw [show (1 - i) * (j * (t - (beta - n))) = (j * (1 - i)) * (t - (beta - n)) by ring, ji] at h
      have e : a - m = 1 + beta - n - t := by rw [hbeta, hn, ht]; ring
      rw [ef, e]; linarith
    have P3' : i + f ≤ 1 + d := by
      have ef : f = (1 - i) * (1 + r + p * t) := by rw [ht, e1r]; linear_combination -hR - s1 * pb
      have h := mul_le_mul_of_nonneg_left P3 j1.le
      have ed : d = (1 - i) * (p * b) := by rw [← pb]; ring
      rw [ef, ed]; linarith
    have Q1 : 1 - b + (1 - J - c) / k * m < 0 := by
      have k0 : 0 < k := (mul_nonneg J0.le (show 0 ≤ m by have := mul_pos b0 s10; linarith)).trans_lt km
      have e : 1 - b + (1 - J - c) / k * m = ((1 - b) * k + m * (1 - J - c)) / k := by field_simp
      rw [e]; exact div_neg_of_neg_of_pos A1 k0
    have Q2 : (1 - c - k) / J + m < b := by
      have e : (1 - c - k) / J + m = (1 - c - k + J * m) / J := by field_simp
      rw [e, div_lt_iff₀ J0]; linarith
    have Z2 : (f - d * s1) / (1 - i) - b * s1 < z := by rw [← hRdef, ← ht]; exact z2
    have Z3 : a < (m + z) * ((b * (1 - i) - d * (a - 1)) / (b * f - d * m)) := by
      have ef : f = (1 - i) * (R + p * t) := by rw [ht]; linear_combination -hR - s1 * pb
      have em : m = n + t := by rw [hn, ht]; ring
      have e : (b * (1 - i) - d * (a - 1)) / (b * f - d * m) = Gq := by
        have h1 : b * (1 - i) - d * (a - 1) = (b * (1 - i)) * (1 - p * beta) := by rw [← pb, ea]; ring
        have h2 : b * f - d * m = (b * (1 - i)) * (R - p * n) := by rw [← pb, ef, em]; ring
        rw [h1, h2, hGq, mul_div_mul_left _ _ (mul_pos b0 j1).ne']
      rw [e]; exact z4
    have Z4 : H - b * s0 < z := by rw [bs0]; linarith only [z3]
    have Z5 : 1 - b - (1 - J - c) / k * z < 0 := by
      have k0 : 0 < k := (mul_nonneg J0.le (show 0 ≤ m by have := mul_pos b0 s10; linarith)).trans_lt km
      have h : (b - 1) * (y * R - t) - z * (b - y) = b / c * ((b - 1) * k + z * (1 - J - c)) := by
        have h1 : y * R - t = b * k / c := by
          rw [eq_div_iff c0.ne', ht]; linear_combination yR
        have h2 : b - y = b * (J + c - 1) / c := by
          rw [eq_div_iff c0.ne']; linear_combination -yc
        rw [h1, h2]; field_simp; ring
      have h3 : 0 < (b - 1) * k + z * (1 - J - c) :=
        pos_of_mul_pos_right (show 0 < b / c * ((b - 1) * k + z * (1 - J - c)) by rw [← h]; linarith) (div_pos b0 c0).le
      have e : 1 - b - (1 - J - c) / k * z = -(((b - 1) * k + z * (1 - J - c)) / k) := by field_simp; ring
      rw [e]; exact neg_neg_of_pos (div_pos h3 k0)
    have Z6 : b * s0 + m * (a - m) / (z + 2 * m - a) < f / (1 - i + d) := by
      have ef : f = (1 - i) * (R + p * t) := by rw [ht]; linear_combination -hR - s1 * pb
      have e : f / (1 - i + d) = Fq := by
        have h1 : 1 - i + d = (1 - i) * (1 + p * b) := by rw [← pb]; ring
        rw [h1, ef, hFq, mul_div_mul_left _ _ j1.ne']
      rw [e, bs0]; exact z6
    refine hN fun Am => ?_
    have W : StoppedWall.Ring w U V a b m i d f J c k := ⟨Ri.a0, Ri.a1, Ri.a2, Ri.a3, Ri.a4, Ri.b0, Ri.b1, Ri.b2, Ri.b3, Ri.b4,
      Ri.hm, Ri.hA, Ri.hB, c0, d0, iJ, J1⟩
    exact FarView.solid (W.map Am) e1 e2 es s10 mbs Kc P1' P2' P3' Q1 wl (fun _ => ⟨ck, mb⟩) Q2 z1 Z2 Z3 Z4 Z5 Z6
  let Sh : Shape :=
    { n := n, y := y, beta := beta, b := b, x := x, t := t, p := p, r := r, j := j, n0 := n0, y0 := y0, beta0 := beta0, t0 := t0,
      p0 := p0, r0 := r0, pj := pj, jx := jx, pbeta := pbeta, Rpn := Rpn, b1 := b1, yb := yb, B0 := B0, e0 := e0, wall := wall,
      H1 := H1', H2 := H2, H3 := H3, H4 := H4 }
  refine ⟨Sh, ⟨q, l, sig, v, q0, l0, sig0, v0, vn', l1, S1, S2, S3, S4, S6, S9⟩, fun ord => ?_, rfl, hx, hy, ht, hr.trans (by rw [hRdef]), hbeta,
    hn, hp⟩
  have ord' : (1 + r) * x * (b - (n + t)) < n * ((b - (n + t)) + (n - x + y * r)) := ord
  have g0 : 0 < n - x + y * r := by
    by_contra! g0
    have h1 := mul_nonneg n0.le (neg_nonneg.2 g0)
    have h2 := mul_nonneg (mul_nonneg r0.le x0.le) B0
    have h3 := mul_nonneg (show 0 ≤ x - n by have := mul_pos y0 r0; linarith) B0
    linarith
  have nz0 := h00 g0
  have eell : ell * ((b - (n + t)) + (n - x + y * r)) = (b - (n + t)) * x := by
    rw [← Bg, ← em0, ← mul_assoc, ell', mul_assoc, JX]
  obtain ⟨L, L0, l7, lr⟩ := r8 ⟨by
      refine lt_of_mul_lt_mul_right (a := (b - (n + t)) + (n - x + y * r)) ?_ Bg0.le
      have e : (R * ell + b * s1) * ((b - (n + t)) + (n - x + y * r))
          = (1 + r) * x * (b - (n + t)) + t * ((b - (n + t)) + (n - x + y * r)) := by
        linear_combination R * eell - x * (b - (n + t)) * hr - ((b - (n + t)) + (n - x + y * r)) * ht
      rw [e, em0]; linarith, by rw [bs0, em0]; linarith, by
      refine le_of_mul_le_mul_right (a := (b - (n + t)) + (n - x + y * r)) ?_ Bg0
      have e : m * ((b - (n + t)) + (n - x + y * r)) - (H * ell + b * s0) * ((b - (n + t)) + (n - x + y * r))
          = (n - x + y * r) * (b - (n + t)) + (n - z0) * (n - x + y * r) := by
        rw [bs0, em0]; linear_combination -H * eell - (b - (n + t)) * Hx
      have h1 := mul_nonneg g0.le B0
      have h2 := mul_pos nz0 g0
      linarith⟩
  have ea : a = 1 + beta := by rw [hbeta]; ring
  have eN : c * m + b * k = c * (n + y * (1 + r)) := by
    have e1r : 1 + r = R := by rw [hr]; ring
    rw [e1r, em0]; linear_combination c * ht - yR
  rw [eN, ea] at lr
  rw [ea, ← hn] at l7
  refine ⟨L, L0, l7, ?_⟩
  refine le_of_mul_le_mul_left ?_ c0
  show c * ((1 + beta) * (q + sig * L) + (n + y * (1 + r)) * l) ≤ c * (((1 + beta) - (n + y * (1 + r))) * L)
  linarith

/-- The case `g ≤ 0` of the main case is not empty: a solid with `c m ≤ b (1 - k)`. -/
example : ∃ N : Nums, N.Label ∧ Main N ∧ N.c * N.m ≤ N.b * (1 - N.k) :=
  ⟨⟨4, 27/10, 11/10, 3/7, 27/70, 51/70, 175/383, 216/383, 252/383, 283/415, 121/2241, 1/27⟩, by constructor <;> norm_num,
    by norm_num [Main], by norm_num⟩

end MinimalityExtra.PentagonalBipyramid.OpenShape
