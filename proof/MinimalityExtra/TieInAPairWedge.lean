module

public import MinimalityExtra.TieInAPairTwoLarge

/-!
# A tie in a pair with a third entry `1`

The notation is that of `TieInAPairRows.lean`, with `q = g 2 = 1`: `Z = p I + J`. Put `n = (1 - v) / b` and `a = (b - 1) / v`.

`wedge_core`: if `1 < p`, `v < 1` and `(1 - u) (b - 1) ≤ v (p - 1)`, the solid is locally Rupert. In the coordinates of `P 0`, `P 1`, `P 2`
the two planes are `n x₀ + (1 - u) x₁ + x₂ = 1` (of `K`, `X`, `Y`) and `x₀ + (1 - p) x₁ - a x₂ = 1` (of `I`, `Y`, `Z`). The view along the line in
which they meet has the outline `Y`, `X`, `J`, `I` or `Y`, `X`, `J`, `T`, `I`. One vector identity gives `0 ≥ |K|²` from the products of `K` with
this view, with `Z - Y` and with `I`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {N : Nums} {P : Fin 3 → ℝ³}

/-- The direction of the line in which the planes `n x₀ + (1 - u) x₁ + x₂ = 1` and `x₀ + (1 - p) x₁ - a x₂ = 1` meet. -/
noncomputable def wedgeView (N : Nums) (n a : ℝ) : Fin 3 → ℝ := ![-(N.p - 1 - a * (1 - N.u)), -(1 + a * n), n * (N.p - 1) + (1 - N.u)]

/-- The determinant of three points at `wedgeView` is the oriented area of their values in the two planes. -/
theorem cdet_wedgeView (N : Nums) (n a : ℝ) (A B C : Fin 3 → ℝ) :
    cdet A B C (wedgeView N n a) =
      ((B 0 + (1 - N.p) * B 1 - a * B 2) - (A 0 + (1 - N.p) * A 1 - a * A 2)) * ((n * C 0 + (1 - N.u) * C 1 + C 2) - (n * A 0 + (1 - N.u) * A 1 + A 2)) -
      ((n * B 0 + (1 - N.u) * B 1 + B 2) - (n * A 0 + (1 - N.u) * A 1 + A 2)) * ((C 0 + (1 - N.p) * C 1 - a * C 2) - (A 0 + (1 - N.p) * A 1 - a * A 2)) := by
  simp only [cdet, wedgeView, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The outline at `wedgeView`.** If the solid is not locally Rupert, then `K` is not lower than the origin in this view. -/
theorem wedge_view_row (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (p1 : 1 < N.p) (u1 : N.u ≤ 1) (q1 : N.q = 1) (v1 : N.v < 1)
    {n a : ℝ} (hn : N.b * n = 1 - N.v) (hav : a * N.v = N.b - 1) (cond : (1 - N.u) * (N.b - 1) ≤ N.v * (N.p - 1))
    (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : 0 ≤ ⟪P 2, vec P (wedgeView N n a)⟫ := by
  by_contra! k0
  have G' := G
  obtain ⟨-, b, u, v, p, q, c1, c2, c3, sum, -, low⟩ := G'
  rw [ha, q1] at low
  have W := sub_pos.2 sum
  have p0 := sub_pos.2 p1
  have n0 : 0 < n := pos_of_mul_pos_right (a := N.b) (by rw [hn]; linarith) b.le
  have n1 : n < 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h b.le]
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left (by rw [hav]; linarith) v
  obtain ⟨e, he⟩ : ∃ e, e = N.p - 1 - a * (1 - N.u) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + a * n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n * (N.p - 1) + (1 - N.u) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by
    refine nonneg_of_mul_nonneg_left (b := N.v) ?_ v
    have : e * N.v = N.v * (N.p - 1) - (1 - N.u) * (N.b - 1) := by rw [he]; linear_combination -(1 - N.u) * hav
    linarith
  have m0 : 0 < m := by
    have := mul_nonneg a0 n0.le
    linarith
  have M0 : 0 < M := by
    have := mul_pos n0 p0
    linarith
  have pe : N.p = 1 + e + a * (1 - N.u) := by linarith
  obtain ⟨gz, hgz⟩ : ∃ g, g = n * N.p - N.u := ⟨_, rfl⟩
  obtain ⟨gT, hgT⟩ : ∃ g, g = n * N.c₁ + (1 - N.u) * N.c₂ + N.c₃ - 1 := ⟨_, rfl⟩
  obtain ⟨hT, hhT⟩ : ∃ h, h = N.c₁ + (1 - N.p) * N.c₂ - a * N.c₃ - 1 := ⟨_, rfl⟩
  obtain ⟨xh, hxh⟩ : ∃ x, x = N.p + a * N.u := ⟨_, rfl⟩
  have gz0 : gz < 0 := by
    refine neg_of_mul_neg_right (a := N.b) ?_ b.le
    have : N.b * gz = N.p * (1 - N.v) - N.u * N.b := by rw [hgz]; linear_combination N.p * hn
    linarith
  have gT0 : gT < 0 := by
    have x := mul_le_mul_of_nonneg_right n1.le c1.le
    have y := mul_nonneg u.le c2.le
    linarith
  have hT0 : hT < 0 := by
    have x := mul_pos p0 c2
    have y := mul_nonneg a0 c3.le
    linarith
  have xh0 : 0 < xh := by
    have := mul_nonneg a0 u.le
    linarith
  have gzn : gz - (n - 1) = M := by rw [hgz, hM]; ring
  have hg : ∀ j, n * N.e j 0 + (1 - N.u) * N.e j 1 + N.e j 2 - 1 = (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) j := fun j => by
    fin_cases j <;> simp [Nums.e, ha, q1, hgz, hgT]
    all_goals first | ring1 | linear_combination hn
  have hh : ∀ j, N.e j 0 + (1 - N.p) * N.e j 1 - a * N.e j 2 - 1 = (![0, -N.p, -a - 1, -xh, 0, 0, hT] : Fin 7 → ℝ) j := fun j => by
    fin_cases j <;> simp [Nums.e, ha, q1, hxh, hhT]
    all_goals first | ring1 | linear_combination hav | linear_combination -hav
  have cd : ∀ s s' j, cdet (N.e s) (N.e s') (N.e j) (wedgeView N n a) =
      ((![0, -N.p, -a - 1, -xh, 0, 0, hT] : Fin 7 → ℝ) s' - (![0, -N.p, -a - 1, -xh, 0, 0, hT] : Fin 7 → ℝ) s) *
        ((![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) j - (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s) -
      ((![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s' - (![n - 1, -N.u, 0, 0, 0, gz, gT] : Fin 7 → ℝ) s) *
        ((![0, -N.p, -a - 1, -xh, 0, 0, hT] : Fin 7 → ℝ) j - (![0, -N.p, -a - 1, -xh, 0, 0, hT] : Fin 7 → ℝ) s) := fun s s' j => by
    rw [cdet_wedgeView, ← hg, ← hg, ← hg, ← hh, ← hh, ← hh]; ring
  have ne : ∃ i, wedgeView N n a i ≠ 0 := ⟨1, by simp [wedgeView]; linarith⟩
  have vv := real_inner_self_pos.2 (vec_ne hD ne)
  rw [inner_vec] at vv
  -- the three ties that do not depend on the tip
  have d432 : 0 < cdet (N.e 4) (N.e 3) (N.e 2) ![-1, 1, 1] := by
    simp [cdet, Nums.e, ha]
    have := mul_nonneg b.le (sub_nonneg.2 u1)
    linarith
  have d045 : 0 < cdet (N.e 0) (N.e 4) (N.e 5) ![-1, 1, 1] := by
    simp [cdet, Nums.e, q1]
    have := mul_pos v p0
    linarith
  have d312 : 0 < cdet (N.e 3) (N.e 1) (N.e 2) ![-1, 1, 1] := by
    simp [cdet, Nums.e, ha]; linarith
  -- the sides `Y X`, `X J`, `I Y`
  have s43 : Side N (wedgeView N n a) ![-1, 1, 1] 4 3 := by
    intro s s1 s2
    have pos : ∀ x : ℝ, x < 0 → 0 < (-xh - 0) * (x - 0) := fun x h => mul_pos_of_neg_of_neg (by linarith) (by linarith)
    fin_cases s
    · left; rw [cd]; simp; simpa using pos (n - 1) (by linarith)
    · left; rw [cd]; simp; simpa using pos (-N.u) (by linarith)
    · right; exact ⟨by rw [cd]; simp, d432⟩
    · exact absurd rfl s2
    · exact absurd rfl s1
    · left; rw [cd]; simp; simpa using pos gz gz0
    · left; rw [cd]; simp; simpa using pos gT gT0
  have s31 : Side N (wedgeView N n a) ![-1, 1, 1] 3 1 := by
    intro s s1 s2
    have pos : ∀ x y : ℝ, 0 < a * x + y + xh → 0 < (-N.p - -xh) * (x - 0) - (-N.u - 0) * (y - -xh) := fun x y h => by
      refine lt_of_lt_of_eq (mul_pos u h) ?_; rw [hxh]; ring
    fin_cases s
    · left; rw [cd]; simp; simpa using pos (n - 1) 0 (by
        have := mul_nonneg a0 n0.le
        linarith)
    · exact absurd rfl s2
    · rcases e0.lt_or_eq with h | h
      · left; rw [cd]; simp; simpa using pos 0 (-a - 1) (by linarith)
      · right; refine ⟨?_, d312⟩
        rw [cd]; simp
        right; rw [hxh]; linear_combination -h - he
    · exact absurd rfl s1
    · left; rw [cd]; simp; simpa using pos 0 0 (by linarith)
    · left; rw [cd]; simp; simpa using pos gz 0 (by
        have := mul_nonneg (mul_nonneg a0 n0.le) p.le
        have e : a * gz + 0 + xh = a * n * N.p + N.p := by rw [hgz, hxh]; ring
        linarith)
    · left; rw [cd]; simp; simpa using pos gT hT (by
        have e' : a * gT + hT + xh = m * N.c₁ + e * (1 - N.c₂) := by rw [hgT, hhT, hxh, hm, he]; ring
        rw [e']
        exact add_pos_of_pos_of_nonneg (mul_pos m0 c1) (mul_nonneg e0 (by linarith)))
  have s04 : Side N (wedgeView N n a) ![-1, 1, 1] 0 4 := by
    intro s s1 s2
    have pos : ∀ x : ℝ, x < 0 → 0 < -((1 - n) * x) := fun x h => neg_pos.2 (mul_neg_of_pos_of_neg (by linarith) h)
    fin_cases s
    · exact absurd rfl s1
    · left; rw [cd]; simp; simpa using pos (-N.p) (by linarith)
    · left; rw [cd]; simp; simpa using pos (-a - 1) (by linarith)
    · left; rw [cd]; simp; simpa using pos (-xh) (by linarith)
    · exact absurd rfl s2
    · right; exact ⟨by rw [cd]; simp, d045⟩
    · left; rw [cd]; simp; simpa using pos hT hT0
  -- the heights
  have X : ⟪pt N P 3, vec P (wedgeView N n a)⟫ < ⟪pt N P 1, vec P (wedgeView N n a)⟫ := by
    rw [pt3, pt1, ha]
    linarith [mul_neg_of_pos_of_neg u k0]
  have CJ : ⟪pt N P 0, vec P (wedgeView N n a)⟫ ≤ ⟪pt N P 4, vec P (wedgeView N n a)⟫ →
      0 < ⟪pt N P 0, vec P (wedgeView N n a)⟫ := fun h => by
    rw [pt0, pt4] at h
    rw [pt0]
    by_contra! i0
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b1) i0, mul_neg_of_pos_of_neg v k0]
  rw [pt0, pt4] at CJ
  have r0 : wedgeView N n a 0 = -e := by simp [wedgeView, he]
  have r1 : wedgeView N n a 1 = -m := by simp [wedgeView, hm]
  have r2 : wedgeView N n a 2 = M := by simp [wedgeView, hM]
  rw [r0, r1, r2] at vv
  obtain ⟨LK, hLK⟩ : ∃ L, L = e + m - M := ⟨_, rfl⟩
  have LK0 : 0 < LK := by
    have x : LK = e * (1 - n) + N.u * (1 + a * n) := by rw [hLK, hm, hM, he]; ring
    rw [x]
    exact add_pos_of_nonneg_of_pos (mul_nonneg e0 (by linarith)) (mul_pos u (by linarith))
  have W := sub_pos.2 sum
  rcases le_or_gt (N.c₃ * LK) ((1 - (N.c₁ + N.c₂ + N.c₃)) * M) with B | B
  · -- the outline `Y`, `X`, `J`, `T`, `I`
    obtain ⟨L, hL'⟩ : ∃ L, L = N.p * (gT + N.u) - (n - 1 + N.u) * (hT + N.p) := ⟨_, rfl⟩
    have L0 : L ≤ 0 := by
      have : L = N.c₃ * LK - (1 - (N.c₁ + N.c₂ + N.c₃)) * M := by rw [hL', hgT, hhT, hLK, hm, hM, he]; ring
      linarith
    have hF : N.c₃ * (e + m) ≤ M * (1 - (N.c₁ + N.c₂)) := by
      rw [hLK] at B; linarith
    have hTp : 0 < hT + N.p := by
      have x : a * M ≤ (N.p - 1) * (e + m) := by
        have : (N.p - 1) * (e + m) - a * M = N.p * e := by rw [hm, hM, he]; ring
        linarith [mul_nonneg p.le e0]
      have y : a * N.c₃ ≤ (N.p - 1) * (1 - (N.c₁ + N.c₂)) := by
        refine le_of_mul_le_mul_right (a := e + m) ?_ (by linarith)
        have y1 := mul_le_mul_of_nonneg_left hF a0
        have y2 := mul_le_mul_of_nonneg_right x (show 0 ≤ 1 - (N.c₁ + N.c₂) by linarith)
        linarith
      have := mul_pos p c1
      rw [hhT]; linarith
    have xhe : xh = e + (a + 1) := by rw [hxh, he]; ring
    have XT : 0 < a * gT + hT + xh := by
      have e' : a * gT + hT + xh = m * N.c₁ + e * (1 - N.c₂) := by rw [hgT, hhT, hxh, hm, he]; ring
      rw [e']
      exact add_pos_of_pos_of_nonneg (mul_pos m0 c1) (mul_nonneg e0 (by linarith))
    have LX : N.p * (gT + N.u) ≤ (n - 1 + N.u) * (hT + N.p) := by linarith
    have d160 : 0 < cdet (N.e 1) (N.e 6) (N.e 0) ![-1, 1, 1] := by
      simp [cdet, Nums.e]; linarith
    have d601 : 0 < cdet (N.e 6) (N.e 0) (N.e 1) ![-1, 1, 1] := by
      simp [cdet, Nums.e]; linarith
    have s16 : Side N (wedgeView N n a) ![-1, 1, 1] 1 6 := by
      intro s s1 s2
      have pos : ∀ x y : ℝ, 0 < (hT + N.p) * (x + N.u) - (gT + N.u) * (y + N.p) →
          0 < (hT - -N.p) * (x - -N.u) - (gT - -N.u) * (y - -N.p) := fun x y h => by linarith
      have Y : 0 < (hT + N.p) * (0 + N.u) - (gT + N.u) * (0 + N.p) := by
        have := mul_pos (sub_pos.2 n1) hTp
        linarith
      have X' : 0 < (hT + N.p) * (0 + N.u) - (gT + N.u) * (-xh + N.p) := by
        refine lt_of_lt_of_eq (mul_pos u XT) ?_; rw [hxh]; ring
      fin_cases s
      · rcases L0.lt_or_eq with h | h
        · left; rw [cd]; simp; simpa using pos (n - 1) 0 (by linarith)
        · right; refine ⟨?_, d160⟩
          rw [cd]; simp; linear_combination hL' - h
      · exact absurd rfl s1
      · left; rw [cd]; simp; simpa using pos 0 (-a - 1) (by
          refine pos_of_mul_pos_right (a := xh) ?_ xh0.le
          have y1 := mul_nonneg e0 Y.le
          have y2 := mul_pos (show 0 < a + 1 by linarith) X'
          refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos y1 y2) ?_
          rw [xhe]; ring)
      · left; rw [cd]; simp; simpa using pos 0 (-xh) X'
      · left; rw [cd]; simp; simpa using pos 0 0 Y
      · left; rw [cd]; simp; simpa using pos gz 0 (by
          have y := mul_pos M0 hTp
          have z : gz + N.u = n * N.p := by rw [hgz]; ring
          rw [z]
          rw [hM] at y
          linarith)
      · exact absurd rfl s2
    have s60 : Side N (wedgeView N n a) ![-1, 1, 1] 6 0 := by
      intro s s1 s2
      have pos : ∀ x y : ℝ, 0 < -hT * (x - gT) - (n - 1 - gT) * (y - hT) →
          0 < (0 - hT) * (x - gT) - (n - 1 - gT) * (y - hT) := fun x y h => by linarith
      have Y : 0 < -hT * (0 - gT) - (n - 1 - gT) * (0 - hT) := by
        have := mul_pos (sub_pos.2 n1) (neg_pos.2 hT0)
        linarith
      have X' : 0 < -hT * (0 - gT) - (n - 1 - gT) * (-xh - hT) := by
        refine pos_of_mul_pos_right (a := N.p) ?_ p.le
        have y1 := mul_le_mul_of_nonneg_left LX xh0.le
        have y2 := mul_pos (neg_pos.2 hT0) (mul_pos u (show 0 < e + m by linarith))
        have z : N.u * (e + m) = N.p * (1 - n) + xh * (n - 1 + N.u) := by rw [hxh, hm, he]; ring
        rw [z] at y2
        linarith
      fin_cases s
      · exact absurd rfl s2
      · rcases L0.lt_or_eq with h | h
        · left; rw [cd]; simp; simpa using pos (-N.u) (-N.p) (by linarith)
        · right; refine ⟨?_, d601⟩
          rw [cd]; simp; linear_combination hL' - h
      · left; rw [cd]; simp; simpa using pos 0 (-a - 1) (by
          refine pos_of_mul_pos_right (a := xh) ?_ xh0.le
          have y1 := mul_nonneg e0 Y.le
          have y2 := mul_pos (show 0 < a + 1 by linarith) X'
          refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos y1 y2) ?_
          rw [xhe]; ring)
      · left; rw [cd]; simp; simpa using pos 0 (-xh) X'
      · left; rw [cd]; simp; simpa using pos 0 0 Y
      · left; rw [cd]; simp; simpa using pos gz 0 (by
          have y := mul_pos M0 (neg_pos.2 hT0)
          rw [← gzn] at y
          linarith)
      · exact absurd rfl s1
    have o := outline_ev (N := N) (P := P) (r := wedgeView N n a) (d := ![-1, 1, 1]) (c := ![4, 3, 1, 6, 0]) hD ne fun i => by
      fin_cases i
      exacts [s43, s31, s16, s60, s04]
    -- the heights
    have CT : ⟪pt N P 0, vec P (wedgeView N n a)⟫ ≤ ⟪pt N P 6, vec P (wedgeView N n a)⟫ →
        ⟪pt N P 4, vec P (wedgeView N n a)⟫ < ⟪pt N P 0, vec P (wedgeView N n a)⟫ := fun h => by
      by_contra! h'
      have i0 := CJ (by rwa [pt0, pt4] at h')
      rw [pt0, pt6] at h
      have y := mul_le_mul_of_nonneg_left h m0.le
      have z1 := mul_pos (show 0 < e * N.c₂ + m * (1 - N.c₁) from
        add_pos_of_nonneg_of_pos (mul_nonneg e0 c2.le) (mul_pos m0 (by linarith))) i0
      have z2 := mul_neg_of_pos_of_neg (show 0 < M * N.c₂ + m * N.c₃ from add_pos (mul_pos M0 c2) (mul_pos m0 c3)) k0
      have z3 := mul_pos c2 vv
      linarith
    have Tmin : ⟪pt N P 6, vec P (wedgeView N n a)⟫ ≤ ⟪pt N P 1, vec P (wedgeView N n a)⟫ →
        ⟪pt N P 0, vec P (wedgeView N n a)⟫ < ⟪pt N P 6, vec P (wedgeView N n a)⟫ := fun h => by
      by_contra! h'
      rw [pt6, pt1] at h
      rw [pt6, pt0] at h'
      have R : 0 < 1 - (N.c₁ + N.c₂) := by linarith
      have c2' : 0 < 1 - N.c₂ := by linarith
      have y := mul_le_mul_of_nonneg_left h m0.le
      have C2 : 0 < M * (1 - N.c₂) - m * N.c₃ := by
        have := mul_nonneg e0 c3.le
        have := mul_pos M0 c1
        linarith
      have upper : (1 - N.c₂) * (-e * ⟪P 0, vec P (wedgeView N n a)⟫ + -m * ⟪P 1, vec P (wedgeView N n a)⟫ + M * ⟪P 2, vec P (wedgeView N n a)⟫) ≤
          -(e * (1 - N.c₂) + m * N.c₁) * ⟪P 0, vec P (wedgeView N n a)⟫ + (M * (1 - N.c₂) - m * N.c₃) * ⟪P 2, vec P (wedgeView N n a)⟫ := by linarith
      have pos := (mul_pos c2' vv).trans_le upper
      have z2 := mul_neg_of_pos_of_neg C2 k0
      rcases le_or_gt 0 ⟪P 0, vec P (wedgeView N n a)⟫ with i0 | i0
      · have z1 := mul_nonneg (show 0 ≤ e * (1 - N.c₂) + m * N.c₁ from add_nonneg (mul_nonneg e0 c2'.le) (mul_nonneg m0.le c1.le)) i0
        linarith
      · have iR : N.c₃ * ⟪P 2, vec P (wedgeView N n a)⟫ ≤ (1 - (N.c₁ + N.c₂)) * ⟪P 0, vec P (wedgeView N n a)⟫ := by
          have x1 := mul_le_mul_of_nonneg_left h c2.le
          have x2 := mul_le_mul_of_nonneg_left h' c2'.le
          linarith
        have z1 := mul_le_mul_of_nonneg_left iR (show 0 ≤ e * (1 - N.c₂) + m * N.c₁ from add_nonneg (mul_nonneg e0 c2'.le) (mul_nonneg m0.le c1.le))
        have z3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c2'.le (sub_nonneg.2 hF)) k0.le
        have z4 := mul_pos R pos
        linarith
    have finish : ∀ p : Fin 5, (∀ i : Fin 5, i ≠ p → i ≠ p + 1 →
        ⟪pt N P (![4, 3, 1, 6, 0] i), vec P (wedgeView N n a)⟫ < ⟪pt N P (![4, 3, 1, 6, 0] (i - 1)), vec P (wedgeView N n a)⟫ ∨
        ⟪pt N P (![4, 3, 1, 6, 0] i), vec P (wedgeView N n a)⟫ < ⟪pt N P (![4, 3, 1, 6, 0] (i + 1)), vec P (wedgeView N n a)⟫) → False := by
      intro p hp
      have ev : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i : Fin 5, i ≠ p → i ≠ p + 1 →
          ⟪pt N P (![4, 3, 1, 6, 0] i), vec P (wedgeView N n a) + τ • vec P ![-1, 1, 1]⟫ <
            ⟪pt N P (![4, 3, 1, 6, 0] (i - 1)), vec P (wedgeView N n a) + τ • vec P ![-1, 1, 1]⟫ ∨
          ⟪pt N P (![4, 3, 1, 6, 0] i), vec P (wedgeView N n a) + τ • vec P ![-1, 1, 1]⟫ <
            ⟪pt N P (![4, 3, 1, 6, 0] (i + 1)), vec P (wedgeView N n a) + τ • vec P ![-1, 1, 1]⟫ := by
        refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun i1 => eventually_imp_distrib_left.2 fun i2 => ?_
        exact (hp i i1 i2).elim (fun h => (lt_ev _ h).mono fun _ => .inl) fun h => (lt_ev _ h).mono fun _ => .inr
      obtain ⟨τ, o, h⟩ := (o.and ev).exists
      exact hL (locallyRupert_of_outline (by norm_num) (by decide) o p h)
    rcases lt_or_ge ⟪pt N P 6, vec P (wedgeView N n a)⟫ ⟪pt N P 0, vec P (wedgeView N n a)⟫ with ti | it
    · have jt : ⟪pt N P 1, vec P (wedgeView N n a)⟫ < ⟪pt N P 6, vec P (wedgeView N n a)⟫ := by
        by_contra! h
        exact lt_asymm ti (Tmin h)
      refine finish 4 fun i i1 i2 => ?_
      fin_cases i
      · exact absurd rfl i2
      · exact .inr X
      · exact .inr jt
      · exact .inr ti
      · exact absurd rfl i1
    · have yi := CT it
      rcases lt_or_ge ⟪pt N P 1, vec P (wedgeView N n a)⟫ ⟪pt N P 6, vec P (wedgeView N n a)⟫ with jt | tj
      · refine finish 3 fun i i1 i2 => ?_
        fin_cases i
        · exact .inl yi
        · exact .inr X
        · exact .inr jt
        · exact absurd rfl i1
        · exact absurd rfl i2
      · have it' := Tmin tj
        refine finish 2 fun i i1 i2 => ?_
        fin_cases i
        · exact .inl yi
        · exact .inr X
        · exact absurd rfl i1
        · exact absurd rfl i2
        · exact .inl it'
  · -- the outline `Y`, `X`, `J`, `I`
    have s10 : Side N (wedgeView N n a) ![-1, 1, 1] 1 0 := by
      intro s s1 s2
      have pos : ∀ x y : ℝ, 0 < N.p * (x + N.u) - (n - 1 + N.u) * (y + N.p) →
          0 < (0 - -N.p) * (x - -N.u) - (n - 1 - -N.u) * (y - -N.p) := fun x y h => by linarith
      fin_cases s
      · exact absurd rfl s2
      · exact absurd rfl s1
      · left; rw [cd]; simp; simpa using pos 0 (-a - 1) (by
          refine lt_of_lt_of_eq LK0 ?_; rw [hLK, hm, hM, he]; ring)
      · left; rw [cd]; simp; simpa using pos 0 (-xh) (by
          refine lt_of_lt_of_eq (mul_pos u (show 0 < e + m by linarith)) ?_; rw [hxh, hm, he]; ring)
      · left; rw [cd]; simp; simpa using pos 0 0 (by
          have := mul_pos p (sub_pos.2 n1)
          linarith)
      · left; rw [cd]; simp; simpa using pos gz 0 (by
          refine lt_of_lt_of_eq (mul_pos p M0) ?_; rw [hgz, hM]; ring)
      · left; rw [cd]; simp; simpa using pos gT hT (by
          have e' : N.p * (gT + N.u) - (n - 1 + N.u) * (hT + N.p) = N.c₃ * LK - (1 - (N.c₁ + N.c₂ + N.c₃)) * M := by
            rw [hgT, hhT, hLK, hm, hM, he]; ring
          linarith)
    have o := outline_ev (N := N) (P := P) (r := wedgeView N n a) (d := ![-1, 1, 1]) (c := ![4, 3, 1, 0]) hD ne fun i => by
      fin_cases i
      exacts [s43, s31, s10, s04]
    have D := diag_limit (x := pt N P) (a := 4) (b := 3) (c := 1) (d := 0) (V := vec P (wedgeView N n a)) (D := vec P ![-1, 1, 1])
      (o.mono fun τ o => diagonals hL (by decide) o)
    unfold Diag at D
    rcases D with ⟨-, h2, -, h4⟩ | ⟨h1, -, -, -⟩
    swap
    · exact h1.not_gt X
    have i0 := CJ (by rwa [pt0, pt4] at h2)
    rw [pt0, pt1] at h4
    have y := mul_le_mul_of_nonneg_left h4 m0.le
    have z1 := mul_pos (show 0 < e + m by linarith) i0
    have z2 := mul_neg_of_pos_of_neg M0 k0
    linarith

/-- **A third entry `1`, in the coordinates.** -/
theorem wedge_core (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (p1 : 1 < N.p) (u1 : N.u ≤ 1) (q1 : N.q = 1) (v1 : N.v < 1)
    (cond : (1 - N.u) * (N.b - 1) ≤ N.v * (N.p - 1)) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : False := by
  have K := self_pos hD
  have G' := G
  obtain ⟨-, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G'
  rw [ha, q1] at low
  obtain ⟨n, hn⟩ : ∃ n, N.b * n = 1 - N.v := ⟨(1 - N.v) / N.b, mul_div_cancel₀ _ b.ne'⟩
  obtain ⟨a, hav⟩ : ∃ a, a * N.v = N.b - 1 := ⟨(N.b - 1) / N.v, div_mul_cancel₀ _ v.ne'⟩
  have r := wedge_view_row hD G ha b1 p1 u1 q1 v1 hn hav cond hL
  have hZ : N.b * (1 - N.q) < N.p := by rw [q1, sub_self, mul_zero]; exact p
  rcases front hD G ha b1 hZ hL with ⟨-, -, h2, h3, h4⟩ | ⟨A', -⟩
  swap
  · rw [Nums.A, q1, sub_self, mul_zero, sub_zero] at A'
    linarith [mul_pos p (sub_pos.2 v1)]
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left (by rw [hav]; linarith) v
  have n0 : 0 < n := pos_of_mul_pos_right (a := N.b) (by rw [hn]; linarith) b.le
  have s0 : 0 < N.u - N.p * n := by
    refine pos_of_mul_pos_right (a := N.b) ?_ b.le
    have : N.b * (N.u - N.p * n) = N.u * N.b - N.p * (1 - N.v) := by linear_combination -N.p * hn
    linarith
  rw [pt4, pt5, q1] at h3
  rw [pt1, pt5, q1] at h4
  have i0 : 0 ≤ ⟪P 0, P 2⟫ := by
    refine nonneg_of_mul_nonneg_right (a := N.p) ?_ p
    linarith
  rw [inner_vec'] at r
  simp only [wedgeView, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r
  rw [real_inner_comm (P 0) (P 2), real_inner_comm (P 1) (P 2)] at r
  have m0 : 0 < 1 + a * n := by
    have := mul_nonneg a0 n0.le
    linarith
  have x1 := mul_nonneg (mul_nonneg a0 s0.le) i0
  have x2 := mul_nonneg m0.le (sub_nonneg.2 h3)
  have x3 := mul_pos s0 K
  have eI : a * (N.u - N.p * n) + (1 + a * n) * (N.p - N.b) - (N.p - 1 - a * (1 - N.u)) = 0 := by
    linear_combination hav - a * hn
  have eK : (N.u - N.p * n) - (1 + a * n) * N.v + (n * (N.p - 1) + (1 - N.u)) = 0 := by
    linear_combination -n * hav - hn
  have sum0 : (N.u - N.p * n) * ⟪P 2, P 2⟫ + a * (N.u - N.p * n) * ⟪P 0, P 2⟫ +
      (1 + a * n) * (N.p * ⟪P 0, P 2⟫ + 1 * ⟪P 1, P 2⟫ - (N.b * ⟪P 0, P 2⟫ + N.v * ⟪P 2, P 2⟫)) +
      (-(N.p - 1 - a * (1 - N.u)) * ⟪P 0, P 2⟫ + -(1 + a * n) * ⟪P 1, P 2⟫ + (n * (N.p - 1) + (1 - N.u)) * ⟪P 2, P 2⟫) = 0 := by
    linear_combination ⟪P 0, P 2⟫ * eI + ⟪P 2, P 2⟫ * eK
  linarith

end MinimalityExtra.TiePair
