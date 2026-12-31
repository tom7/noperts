module

public import MinimalityExtra.TieInAPairTwoLarge

/-!
# The rest of a tie in a pair

The notation is that of `TieInAPairRows.lean`: the origin is the common point of the three planes, `I, J, K = P 0, P 1, P 2`, `X = J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c 0 • I + c 1 • J + c 2 • K`. Here `u = g 0`, `b = g 1`, `v = b 1`, `p = b 2`, `q = g 2`.
Let `t = c 1 / (1 - ∑ c)` and `A = p (1 - v) - b (1 - q)`.

`near_core`: if `0 < A` and `t (p + q - 1) ≤ 1 - q`, the solid is locally Rupert. One vector identity for three products with `K`: the two sides of
the outline `J`, `K`, `Y`, `Z` in the view `K`, and one product from the view along the plane of `K`, `X`, `Y` and the plane of `T`, `I`, `K`
(`star_view_row`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {N : Nums} {P : Fin 3 → ℝ³}

/-! ## The view along two planes -/

/-- The direction of the line in which the planes `n0 x₀ + (1 - u) x₁ + x₂ = 1` and `t x₀ + (1 + t) x₁ + t x₂ = t` meet, up to the sign. -/
noncomputable def starView (u t n : ℝ) : Fin 3 → ℝ := ![1 + u * t, -(t * (1 - n)), (1 - u) * t - n * (1 + t)]

/-- The determinant of three points at `starView` is the oriented area of their values in the two planes. -/
theorem cdet_starView (u t n : ℝ) (A B C : Fin 3 → ℝ) :
    cdet A B C (starView u t n) =
      ((t * B 0 + (1 + t) * B 1 + t * B 2) - (t * A 0 + (1 + t) * A 1 + t * A 2)) * ((n * C 0 + (1 - u) * C 1 + C 2) - (n * A 0 + (1 - u) * A 1 + A 2)) -
      ((n * B 0 + (1 - u) * B 1 + B 2) - (n * A 0 + (1 - u) * A 1 + A 2)) * ((t * C 0 + (1 + t) * C 1 + t * C 2) - (t * A 0 + (1 + t) * A 1 + t * A 2)) := by
  simp only [cdet, starView, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The outline `J`, `X`, `K`, `I` or `J`, `X`, `K`, `T` at `starView`.** If the solid is not locally Rupert, then `K` is not lower than the origin in this
view. Here `n = (1 - v) / b` and `t = c₂ / (1 - ∑ c)`. -/
theorem star_view_row (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (A0 : 0 < N.A)
    {t n : ℝ} (hn : N.b * n = 1 - N.v) (ht : t * (1 - (N.c₁ + N.c₂ + N.c₃)) = N.c₂) (cell : t * (N.p + N.q - 1) ≤ 1 - N.q)
    (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : 0 ≤ ⟪P 2, vec P (starView N.u t n)⟫ := by
  by_contra! k0
  have G' := G
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G'
  rw [ha] at low
  have w := sub_pos.2 sum
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [ht]; exact c2) w.le
  have pq1 : 0 < N.p + N.q - 1 := by linarith
  have q1 : N.q < 1 := by linarith [mul_pos t0 pq1]
  rw [Nums.A] at A0
  have v1 : N.v < 1 := by
    by_contra! h
    linarith [mul_nonneg p.le (sub_nonneg.2 h), mul_pos b (sub_pos.2 q1)]
  rw [← hn] at A0
  have n0 : 0 < n := pos_of_mul_pos_right (a := N.b) (by rw [hn]; linarith) b.le
  have n1 : n < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h b.le]
  have pn : 1 - N.q < N.p * n := lt_of_mul_lt_mul_left (a := N.b) (by linarith) b.le
  have tn : t * (1 - n) < n := by
    have x := mul_lt_mul_of_pos_left pn (show 0 < 1 + t by linarith)
    have : N.p * t < N.p * (n * (1 + t)) := by linarith
    have := lt_of_mul_lt_mul_left this p.le
    linarith
  have JI : t * (1 - N.u - n) < 1 := by linarith [mul_pos t0 u]
  obtain ⟨fy, hfy⟩ : ∃ f, f = t * (N.b + N.v - 1) := ⟨_, rfl⟩
  obtain ⟨fz, hfz⟩ : ∃ f, f = N.q + t * (N.p + N.q - 1) := ⟨_, rfl⟩
  obtain ⟨gz, hgz⟩ : ∃ g, g = n * N.p + (1 - N.u) * N.q - 1 := ⟨_, rfl⟩
  obtain ⟨gT, hgT⟩ : ∃ g, g = n * N.c₁ + (1 - N.u) * N.c₂ + N.c₃ - 1 := ⟨_, rfl⟩
  have fy0 : 0 < fy := by rw [hfy]; exact mul_pos t0 (by linarith)
  have fy1 : fy < 1 := by
    have e : fy = N.b * (t * (1 - n)) := by rw [hfy]; linear_combination t * hn
    have := mul_lt_mul_of_pos_left tn b
    linarith
  have fz0 : 0 < fz := by rw [hfz]; exact add_pos q (mul_pos t0 pq1)
  have fz1 : fz ≤ 1 := by linarith
  have gz0 : gz < 0 := by
    refine neg_of_mul_neg_right (a := N.b) ?_ b.le
    have e : N.b * gz = N.p * (1 - N.v) + N.q * (1 - N.u) * N.b - N.b := by rw [hgz]; linear_combination N.p * hn
    linarith
  have key : 0 < gz - (n - 1) - fz * (1 - N.u - n) := by
    have e : gz - (n - 1) - fz * (1 - N.u - n) = (N.p + N.q - 1) * (n - t * (1 - N.u - n)) := by rw [hgz, hfz]; ring
    rw [e]
    exact mul_pos pq1 (by linarith [mul_pos t0 u])
  have gT0 : gT < 0 := by
    have x := mul_le_mul_of_nonneg_right n1.le c1.le
    have y := mul_nonneg u.le c2.le
    linarith
  have JT : t * (-gT - N.u) < 1 := by
    have x : -gT - N.u ≤ (1 - N.u) * (1 - (N.c₁ + N.c₂ + N.c₃)) + N.c₁ * (1 - n) := by
      have := mul_nonneg u.le c3.le
      have := mul_nonneg u.le c1.le
      rw [hgT]; linarith
    have y := mul_le_mul_of_nonneg_left x t0.le
    have z := mul_le_mul_of_nonneg_left tn.le c1.le
    have z' : t * ((1 - N.u) * (1 - (N.c₁ + N.c₂ + N.c₃))) ≤ N.c₂ := by
      have := mul_nonneg u.le c2.le
      linear_combination this + (1 - N.u) * ht
    have z'' := mul_le_mul_of_nonneg_right n1.le c1.le
    linarith
  have hg : ∀ j, n * N.e j 0 + (1 - N.u) * N.e j 1 + N.e j 2 - 1 = (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) j := fun j => by
    fin_cases j <;> simp [Nums.e, ha, hgz, hgT]
    · linear_combination hn
  have hf : ∀ j, t * N.e j 0 + (1 + t) * N.e j 1 + t * N.e j 2 - t = (![0, 1, 0, 1 + N.u * t, fy, fz, 0] : Fin 7 → ℝ) j := fun j => by
    fin_cases j <;> simp [Nums.e, ha, hfy, hfz]
    all_goals first | ring1 | linear_combination -ht
  have cd : ∀ s s' j, cdet (N.e s) (N.e s') (N.e j) (starView N.u t n) =
      ((![0, 1, 0, 1 + N.u * t, fy, fz, 0] : Fin 7 → ℝ) s' - (![0, 1, 0, 1 + N.u * t, fy, fz, 0] : Fin 7 → ℝ) s) *
        ((![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) j - (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s) -
      ((![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s' - (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s) *
        ((![0, 1, 0, 1 + N.u * t, fy, fz, 0] : Fin 7 → ℝ) j - (![0, 1, 0, 1 + N.u * t, fy, fz, 0] : Fin 7 → ℝ) s) := fun s s' j => by
    rw [cdet_starView, ← hg, ← hg, ← hg, ← hf, ← hf, ← hf]; ring
  have ne : ∃ i, starView N.u t n i ≠ 0 := ⟨0, by
    have := mul_pos u t0
    simp [starView]; linarith⟩
  have vv := real_inner_self_pos.2 (vec_ne hD ne)
  rw [inner_vec] at vv
  have ut := mul_pos u t0
  -- the two sides at `X`, which do not depend on the fourth corner
  have s13 : ∀ d, Side N (starView N.u t n) d 1 3 := by
    intro d s s1 s2
    have pos : ∀ x y : ℝ, 0 < t * (x + N.u) - y + 1 → 0 < (1 + N.u * t - 1) * (x - -N.u) - (0 - -N.u) * (y - 1) := fun x y h => by
      refine lt_of_lt_of_eq (mul_pos u h) ?_; ring
    fin_cases s
    · left; rw [cd]; simp; simpa using pos (n - 1) 0 (by linarith)
    · exact absurd rfl s1
    · left; rw [cd]; simp; simpa using pos 0 0 (by linarith)
    · exact absurd rfl s2
    · left; rw [cd]; simp; simpa using pos 0 fy (by linarith)
    · left; rw [cd]; simp; simpa using pos gz fz (by
        have x := mul_pos t0 key
        have y := mul_nonneg (sub_nonneg.2 fz1) (sub_pos.2 JI).le
        linarith)
    · left; rw [cd]; simp; simpa using pos gT 0 (by linarith)
  have s32 : ∀ d : Fin 3 → ℝ, 0 < cdet (N.e 3) (N.e 2) (N.e 4) d → Side N (starView N.u t n) d 3 2 := by
    intro d hd s s1 s2
    have pos : ∀ x : ℝ, x < 0 → 0 < (0 - (1 + N.u * t)) * x := fun x h => mul_pos_of_neg_of_neg (by linarith) h
    fin_cases s
    · left; rw [cd]; simp; simpa using pos (n - 1) (by linarith)
    · left; rw [cd]; simp; simpa using pos (-N.u) (by linarith)
    · exact absurd rfl s2
    · exact absurd rfl s1
    · right; exact ⟨by rw [cd]; simp, hd⟩
    · left; rw [cd]; simp; simpa using pos gz gz0
    · left; rw [cd]; simp; simpa using pos gT gT0
  have finish : ∀ (e : Fin 7) (d : Fin 3 → ℝ), Function.Injective ![1, 3, 2, e] → Side N (starView N.u t n) d 2 e → Side N (starView N.u t n) d e 1 →
      0 < cdet (N.e 3) (N.e 2) (N.e 4) d →
      ⟪pt N P e, vec P (starView N.u t n)⟫ ≤ ⟪pt N P 1, vec P (starView N.u t n)⟫ ∧ ⟪pt N P e, vec P (starView N.u t n)⟫ ≤ ⟪pt N P 2, vec P (starView N.u t n)⟫ := by
    intro e d inj h2 h1 hd
    have o := outline_ev (N := N) (P := P) (r := starView N.u t n) (d := d) (c := ![1, 3, 2, e]) hD ne fun i => by
      fin_cases i
      exacts [s13 d, s32 d hd, h2, h1]
    have L := diag_limit (x := pt N P) (a := 1) (b := 3) (c := 2) (d := e) (V := vec P (starView N.u t n)) (D := vec P d) (o.mono fun τ o => diagonals hL inj o)
    unfold Diag at L
    rcases L with ⟨-, h2, -, h4⟩ | ⟨-, h2, -, -⟩
    · exact ⟨h2, h4⟩
    · rw [pt1, pt3, ha] at h2
      linarith [mul_neg_of_pos_of_neg u k0]
  have d32 : 0 < cdet (N.e 3) (N.e 2) (N.e 4) ![1, 0, 0] := by
    simp [cdet, Nums.e, ha]; linarith
  rcases le_or_gt (n - 1) gT with B | B
  · have s20 : Side N (starView N.u t n) ![1, 0, 0] 2 0 := by
      intro s s1 s2
      have pos : ∀ y : ℝ, 0 < y → 0 < -((n - 1) * y) := fun y h => neg_pos.2 (mul_neg_of_neg_of_pos (by linarith) h)
      fin_cases s
      · exact absurd rfl s2
      · left; rw [cd]; simp; simpa using pos 1 one_pos
      · exact absurd rfl s1
      · left; rw [cd]; simp; simpa using pos (1 + N.u * t) (by linarith)
      · left; rw [cd]; simp; simpa using pos fy fy0
      · left; rw [cd]; simp; simpa using pos fz fz0
      · right; exact ⟨by rw [cd]; simp, by simp [cdet, Nums.e]; linarith⟩
    have s01 : Side N (starView N.u t n) ![1, 0, 0] 0 1 := by
      intro s s1 s2
      have pos : ∀ x y : ℝ, 0 < x - (n - 1) - (-N.u - (n - 1)) * y → 0 < (1 - 0) * (x - (n - 1)) - (-N.u - (n - 1)) * (y - 0) := fun x y h => by
        linarith
      fin_cases s
      · exact absurd rfl s1
      · exact absurd rfl s2
      · left; rw [cd]; simp; simpa using pos 0 0 (by linarith)
      · left; rw [cd]; simp; simpa using pos 0 (1 + N.u * t) (by
          have := mul_pos u (sub_pos.2 JI)
          linarith)
      · left; rw [cd]; simp; simpa using pos 0 fy (by
          have := mul_pos (sub_pos.2 n1) (sub_pos.2 fy1)
          have := mul_pos u fy0
          linarith)
      · left; rw [cd]; simp; simpa using pos gz fz (by linarith)
      · rcases B.lt_or_eq with B | B
        · left; rw [cd]; simp; linarith
        · right; refine ⟨by rw [cd]; simp [← B], ?_⟩
          simp [cdet, Nums.e]; linarith
    obtain ⟨h1, h2⟩ := finish 0 _ (by decide) s20 s01 d32
    rw [pt0, pt1] at h1
    rw [pt0, pt2] at h2
    generalize vec P (starView N.u t n) = W at vv k0 h1 h2
    simp [starView] at vv
    have x1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg t0.le (sub_pos.2 n1).le)
    have x2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - t * (1 - N.u - n) by linarith)
    have x3 := mul_neg_of_pos_of_neg (sub_pos.2 n1) k0
    linarith
  · have d32' : 0 < cdet (N.e 3) (N.e 2) (N.e 4) ![0, -1, 1] := by
      simp [cdet, Nums.e, ha]
      have := mul_pos u b
      linarith
    have s26 : Side N (starView N.u t n) ![0, -1, 1] 2 6 := by
      intro s s1 s2
      have pos : ∀ y : ℝ, 0 < y → 0 < -(gT * y) := fun y h => neg_pos.2 (mul_neg_of_neg_of_pos gT0 h)
      fin_cases s
      · right; refine ⟨by rw [cd]; simp, ?_⟩
        simp [cdet, Nums.e]; linarith
      · left; rw [cd]; simp; simpa using pos 1 one_pos
      · exact absurd rfl s1
      · left; rw [cd]; simp; simpa using pos (1 + N.u * t) (by linarith)
      · left; rw [cd]; simp; simpa using pos fy fy0
      · left; rw [cd]; simp; simpa using pos fz fz0
      · exact absurd rfl s2
    have s61 : Side N (starView N.u t n) ![0, -1, 1] 6 1 := by
      intro s s1 s2
      have pos : ∀ x y : ℝ, 0 < x - gT - (-N.u - gT) * y → 0 < (1 - 0) * (x - gT) - (-N.u - gT) * (y - 0) := fun x y h => by
        linarith
      fin_cases s
      · left; rw [cd]; simp; linarith
      · exact absurd rfl s2
      · left; rw [cd]; simp; simpa using pos 0 0 (by linarith)
      · left; rw [cd]; simp; simpa using pos 0 (1 + N.u * t) (by
          have := mul_pos u (sub_pos.2 JT)
          linarith)
      · left; rw [cd]; simp; simpa using pos 0 fy (by
          have := mul_pos (neg_pos.2 gT0) (sub_pos.2 fy1)
          have := mul_pos u fy0
          linarith)
      · left; rw [cd]; simp; simpa using pos gz fz (by
          have := mul_nonneg (show 0 ≤ n - 1 - gT by linarith) (sub_nonneg.2 fz1)
          linarith)
      · exact absurd rfl s1
    obtain ⟨h1, h2⟩ := finish 6 _ (by decide) s26 s61 d32'
    rw [pt6, pt1] at h1
    rw [pt6, pt2] at h2
    generalize vec P (starView N.u t n) = W at vv k0 h1 h2
    simp [starView] at vv
    have mu : 0 ≤ (1 + N.u * t) * (1 - N.c₂) - N.c₁ * (t * (1 - n)) := by
      have x := mul_le_mul_of_nonneg_left tn.le c1.le
      have y := mul_le_mul_of_nonneg_left (show N.c₁ ≤ 1 - N.c₂ by linarith) n0.le
      have z := mul_nonneg ut.le (show 0 ≤ 1 - N.c₂ by linarith)
      have : n * (1 - N.c₂) ≤ 1 - N.c₂ := mul_le_of_le_one_left (by linarith) n1.le
      linarith
    have lam : 0 ≤ (1 + N.u * t) * N.c₂ + t * (1 - n) * N.c₁ :=
      add_nonneg (mul_nonneg (by linarith) c2.le) (mul_nonneg (mul_nonneg t0.le (sub_pos.2 n1).le) c1.le)
    have x1 := mul_nonpos_of_nonneg_of_nonpos lam (sub_nonpos.2 h1)
    have x2 := mul_nonpos_of_nonneg_of_nonpos mu (sub_nonpos.2 h2)
    have kap : 0 < (1 + N.u * t) * (1 - (N.c₁ + N.c₂ + N.c₃)) + (1 - n) * N.c₁ :=
      add_pos (mul_pos (by linarith) w) (mul_pos (sub_pos.2 n1) c1)
    have x3 := mul_neg_of_pos_of_neg kap k0
    have x4 := mul_pos c1 vv
    linarith

/-- **A tie in a pair with a small tip coordinate, in the coordinates.** -/
theorem near_core (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (hZ : N.b * (1 - N.q) < N.p) (A0 : 0 < N.A)
    {t : ℝ} (ht : t * (1 - (N.c₁ + N.c₂ + N.c₃)) = N.c₂) (cell : t * (N.p + N.q - 1) ≤ 1 - N.q) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  have K := self_pos hD
  have G' := G
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G'
  rw [ha] at low
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [ht]; exact c2) (sub_pos.2 sum).le
  have q1 : N.q < 1 := by linarith [mul_pos t0 (show 0 < N.p + N.q - 1 by linarith)]
  obtain ⟨n, hn⟩ : ∃ n, N.b * n = 1 - N.v := ⟨(1 - N.v) / N.b, mul_div_cancel₀ _ b.ne'⟩
  have r := star_view_row hD G ha b1 A0 hn ht cell hL
  rcases front hD G ha b1 hZ hL with ⟨-, h1, -, h3, -⟩ | ⟨A', -⟩
  swap
  · exact lt_asymm A0 A'
  have v1 : N.v < 1 := by
    by_contra! h
    rw [Nums.A] at A0
    linarith [mul_nonneg p.le (sub_nonneg.2 h), mul_pos b (sub_pos.2 q1)]
  have n1 : n < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h b.le]
  have m0 : 0 < t * (1 - n) := mul_pos t0 (sub_pos.2 n1)
  have den : 0 < N.b - N.p * (1 - N.v) - N.q * N.b * (1 - N.u) := by linarith
  obtain ⟨ga, hga⟩ : ∃ g, g * (N.b - N.p * (1 - N.v) - N.q * N.b * (1 - N.u)) = N.b := ⟨N.b / _, div_mul_cancel₀ _ den.ne'⟩
  have ga0 : 0 < ga := pos_of_mul_pos_left (by rw [hga]; exact b) den.le
  obtain ⟨be, hbe⟩ : ∃ e, e * (t * (1 - n)) = ga * N.q := ⟨ga * N.q / _, div_mul_cancel₀ _ m0.ne'⟩
  have be0 : 0 < be := pos_of_mul_pos_left (by rw [hbe]; exact mul_pos ga0 q) m0.le
  obtain ⟨al, hal⟩ : ∃ l, l * N.b = ga * (N.p - N.b) + be * (1 + N.u * t) := ⟨_ / N.b, div_mul_cancel₀ _ b.ne'⟩
  have al0 : 0 ≤ al := by
    have x : 0 ≤ (N.p - N.b) * (t * (1 - n)) + N.q * (1 + N.u * t) := by
      have ut := mul_pos u t0
      rcases le_or_gt N.b N.p with h | h
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 h) m0.le) (mul_nonneg q.le (by linarith))
      · have pn : 1 - N.q < N.p * n := by
          refine lt_of_mul_lt_mul_left (a := N.b) ?_ b.le
          rw [Nums.A, ← hn] at A0
          linarith
        have tn : t * (1 - n) < n := by
          have y := mul_lt_mul_of_pos_left pn (show 0 < 1 + t by linarith)
          have : N.p * t < N.p * (n * (1 + t)) := by linarith
          have := lt_of_mul_lt_mul_left this p.le
          linarith
        have bm : N.b * (t * (1 - n)) ≤ 1 := by
          have := mul_lt_mul_of_pos_left tn b
          linarith
        have y1 := mul_le_mul_of_nonneg_right (show N.b - N.p ≤ N.b * N.q by linarith) m0.le
        have y2 := mul_le_mul_of_nonneg_left bm q.le
        have y3 := mul_nonneg q.le ut.le
        linarith
    refine nonneg_of_mul_nonneg_left (b := N.b * (t * (1 - n))) ?_ (mul_pos b m0)
    have e : al * (N.b * (t * (1 - n))) = ga * ((N.p - N.b) * (t * (1 - n)) + N.q * (1 + N.u * t)) := by
      linear_combination t * (1 - n) * hal + (1 + N.u * t) * hbe
    rw [e]
    exact mul_nonneg ga0.le x
  have eI : -(al * N.b) + be * (1 + N.u * t) + ga * (N.p - N.b) = 0 := by linear_combination -hal
  have eJ : -(be * (t * (1 - n))) + ga * N.q = 0 := by linear_combination -hbe
  have eK : al * (1 - N.v) + be * ((1 - N.u) * t - n * (1 + t)) - ga * N.v + 1 = 0 := by
    refine (mul_eq_zero.1 (show N.b * (al * (1 - N.v) + be * ((1 - N.u) * t - n * (1 + t)) - ga * N.v + 1) = 0 from ?_)).resolve_left b.ne'
    linear_combination (ga * N.p - (al + ga) * N.b) * hn + n * N.b * hal + (1 - N.u) * N.b * hbe - hga
  rw [pt4, pt2] at h1
  rw [pt4, pt5] at h3
  rw [inner_vec'] at r
  simp only [starView, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r
  rw [real_inner_comm (P 0) (P 2), real_inner_comm (P 1) (P 2)] at r
  have x1 := mul_nonneg al0 (sub_nonneg.2 h1)
  have x2 := mul_nonneg be0.le r
  have x3 := mul_nonneg ga0.le (sub_nonneg.2 h3)
  have sum0 : al * (⟪P 2, P 2⟫ - (N.b * ⟪P 0, P 2⟫ + N.v * ⟪P 2, P 2⟫)) +
      be * ((1 + N.u * t) * ⟪P 0, P 2⟫ + -(t * (1 - n)) * ⟪P 1, P 2⟫ + ((1 - N.u) * t - n * (1 + t)) * ⟪P 2, P 2⟫) +
      ga * (N.p * ⟪P 0, P 2⟫ + N.q * ⟪P 1, P 2⟫ - (N.b * ⟪P 0, P 2⟫ + N.v * ⟪P 2, P 2⟫)) + ⟪P 2, P 2⟫ = 0 := by
    linear_combination ⟪P 0, P 2⟫ * eI + ⟪P 1, P 2⟫ * eJ + ⟪P 2, P 2⟫ * eK
  linarith

end MinimalityExtra.TiePair
