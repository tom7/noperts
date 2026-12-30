module

public import MinimalityExtra.PentagonalBipyramid.CornerWitnesses
public import MinimalityExtra.PentagonalBipyramid.CornerInsideBounds
public import MinimalityExtra.PentagonalBipyramid.ThinCorner

@[expose] public section

/-!
# The corner case: from the class to a system in few letters

Outside the region of the first witness (`Nums.SqueezeWindow`), and with the corner of the polygon of the views inside the far wall of the
face `126`, the numbers of the shape satisfy a system of polynomial inequalities (`LowFGap.Gap`) in
`x = 1 - J`, `y = 1 - c`, `s = s1`, `u = (s0 - s1) / s1`, `p = (c s1 - (1 - J - k)) / s1`, `g = (1 - k) / c - m / b`, `e = 1 / b`.
-/

open Finset MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open scoped RealInnerProductSpace Topology

namespace MinimalityExtra.PentagonalBipyramid

namespace LowFGap

/-- The hypotheses of the class, divided by `b`: `e = 1 / b`, `μ = m / b`, `A = (a - 1) / b`, `w = c s - (1 - J - k)`, `δ = s0 - s`, `R` is the second number of
`Nums.SqueezeWindow`, `t = (c + k - 1) / J / (1 - μ)`. -/
structure Core (J c k i d f H s δ A μ e w R t : ℝ) : Prop where
  e0 : 0 < e
  i0 : 0 < i
  d0 : 0 < d
  c0 : 0 < c
  k0 : 0 < k
  iJ : i < J
  J1 : J < 1
  c1 : c < 1
  s0 : 0 < s
  δ0 : 0 < δ
  w0 : 0 < w
  e1 : J * H + c * (s + δ) + k = 1
  e2 : i * H - d * (s + δ) + f = 1
  ew : (1 - i) * w = (1 - J) * (d * δ + i * (1 - H))
  hw : w = c * s - (1 - J - k)
  wr : w < c * s
  di : d * e < i
  Jc : 1 ≤ J + c
  ck : 1 < c + k
  se : s < e
  gr : e < (J + c * e) * (s + δ)
  H0 : 0 < H
  fd : J * (f - d) ≤ (1 - i) * (1 - c - k)
  K : d * A < 1 - i
  A4 : J + k - 1 < c * (A - μ)
  P : 1 - f ≤ d * (A + e - μ)
  st1 : w * (1 - s + w) ≤ c * (1 - c) * ((e + μ - s) * (A - μ + s))
  st2 : w * (1 - s + w) ≤ c * (1 - c) * (s * (1 - s))
  up : s + δ < μ
  μ1 : μ < 1
  pent : k * J * (1 - (s + δ)) * (1 - μ) ≤ ((1 - J) * (μ - (s + δ)) + (c + k) * (1 - μ) * (s + δ)) * (c + k - 1)
  wall : (d * (A + e - μ) - (1 - f)) * ((1 - e) * k - μ * (1 - J - c)) ≤ (A + e) * k * (i - d * e)
  hR : (1 - J) * R = 1 - J + w
  ht : J * (1 - μ) * t = c + k - 1
  nw : 0 < H - δ * R / s → (1 + d - f) / i * (H - δ * R / s + s * t - μ * t) ≤ (H - δ * R / s) * (R * (s + δ) / s + (s + δ) * t - μ * t)

/-- The class, not the first witness, and the corner inside the far wall give `Core`. -/
theorem core_of_class {N : Nums} (L : N.Label) (F : N.LowFCorner) (C : N.CornerLeft) (W : ¬ N.SqueezeWindow)
    (I : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c))) :
    Core N.J N.c N.k N.i N.d N.f N.H N.s1 (N.s0 - N.s1) ((N.a - 1) / N.b) (N.m / N.b) (1 / N.b) (N.c * N.s1 - (1 - N.J - N.k)) ((N.f - N.d * N.s1) / (1 - N.i))
      ((N.c + N.k - 1) / N.J / (1 - N.m / N.b)) := by
  obtain ⟨⟨A1, A2, A3, A4⟩, K, km, fd, Jc, g, Jk, c1, bs, H0, ⟨ck, wall, star⟩, P⟩ := F
  have st := star I
  have mb := L.m_lt_b A4 K fd ck.le H0
  obtain ⟨up, _, pent⟩ := C
  have b0 := L.b0
  have s10 := L.s10
  have i1 := sub_pos.2 L.i1
  have J1 := sub_pos.2 L.J1
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ i1.ne'
  have μ1 : N.m / N.b < 1 := (div_lt_one b0).2 mb
  have E : ∀ {p q : ℝ}, (q - p) / N.b > 0 → p < q := fun h => by
    have := (div_pos_iff_of_pos_right b0).1 h; linarith
  have hs : N.s1 + (N.s0 - N.s1) = N.s0 := by ring
  refine ⟨by positivity, L.i0, L.d0, L.c0, L.k0, L.iJ, L.J1, c1, s10, sub_pos.2 L.s01, by linarith [L.R1], by rw [hs]; exact L.e1, by rw [hs]; exact L.e2,
    ?_, rfl, by linarith, ?_, Jc, ck, ?_, ?_, H0, fd, ?_, ?_, ?_, ?_, st.2, ?_, μ1, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination L.es + (1 - N.J) * L.e2
  · rw [mul_one_div, div_lt_iff₀ b0]; exact L.di
  · rw [lt_div_iff₀ b0]; linarith
  · rw [hs, div_lt_iff₀ b0]
    have : (N.J + N.c * (1 / N.b)) * N.s0 * N.b = (N.b * N.J + N.c) * N.s0 := by field_simp
    rw [this]; exact g
  · rw [← mul_div_assoc, div_lt_iff₀ b0]; linarith
  · rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ b0]; linarith
  · rw [← add_div, ← sub_div, ← mul_div_assoc, le_div_iff₀ b0]; linarith
  · have : (1 / N.b + N.m / N.b - N.s1) * ((N.a - 1) / N.b - N.m / N.b + N.s1) = (1 + N.m - N.b * N.s1) * (N.a - 1 - N.m + N.b * N.s1) / N.b ^ 2 := by field_simp
    rw [this, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [st.1]
  · rw [hs, lt_div_iff₀ b0]; linarith
  · rw [hs]
    have e1 : N.k * N.J * (1 - N.s0) * (1 - N.m / N.b) = N.k * N.J * (1 - N.s0) * (N.b - N.m) / N.b := by field_simp
    have e2 : ((1 - N.J) * (N.m / N.b - N.s0) + (N.c + N.k) * (1 - N.m / N.b) * N.s0) * (N.c + N.k - 1) =
        ((1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0) * (N.c + N.k - 1) / N.b := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right pent b0.le
  · have e1 : (N.d * ((N.a - 1) / N.b + 1 / N.b - N.m / N.b) - (1 - N.f)) * ((1 - 1 / N.b) * N.k - N.m / N.b * (1 - N.J - N.c)) =
        (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) / N.b ^ 2 := by field_simp; ring
    have e2 : ((N.a - 1) / N.b + 1 / N.b) * N.k * (N.i - N.d * (1 / N.b)) = N.a * N.k * (N.i * N.b - N.d) / N.b ^ 2 := by field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right wall.le (by positivity)
  · linear_combination L.R_eq hR
  · have := L.J0.ne'
    have := (sub_pos.2 μ1).ne'
    field_simp
  · intro h
    rw [hs]
    unfold Nums.SqueezeWindow at W
    have := not_lt.1 (not_and.1 W h)
    exact this

section
variable {J c k i d f H s δ A μ e w R t : ℝ} (h : Core J c k i d f H s δ A μ e w R t)
include h

theorem Core.J0 : 0 < J := h.i0.trans h.iJ
theorem Core.i1 : 0 < 1 - i := sub_pos.2 (h.iJ.trans h.J1)
/-- `J (1 - H) = w + c δ`. -/
theorem Core.Jh : J * (1 - H) = w + c * δ := by linear_combination (-1 : ℝ) * h.e1 - h.hw
theorem Core.h0 : 0 < 1 - H := by
  refine pos_of_mul_pos_right (a := J) ?_ h.J0.le
  rw [h.Jh]; exact add_pos h.w0 (mul_pos h.c0 h.δ0)
theorem Core.s1 : 0 < 1 - (s + δ) := sub_pos.2 (h.up.trans h.μ1)
/-- The row `J (f - d) ≤ (1 - i) (1 - c - k)` in the letter `h = 1 - H`. -/
theorem Core.I5 : J * (1 - H) + c * (1 - i) * (1 - (s + δ)) ≤ (1 - (s + δ)) * (J * d) := by
  linear_combination h.fd + (-J) * h.e2 - (1 - i) * h.e1
theorem Core.Jd : c * (1 - i) ≤ J * d := by
  refine le_of_mul_le_mul_left ?_ h.s1
  linarith [h.I5, mul_pos h.J0 h.h0]

theorem Core.row2 : (1 - J) * c * (δ + s * (1 - H)) ≤ J * w := by
  refine le_of_mul_le_mul_left ?_ h.i1
  have h0 := h.h0
  have a1 := mul_le_mul_of_nonneg_right h.Jd h.δ0.le
  have a2 : c * (1 - i) * (s * (1 - H)) ≤ J * i * (1 - H) := by
    have b1 := mul_le_mul_of_nonneg_right h.Jd (mul_pos h.s0 h0).le
    have b2 := mul_lt_mul_of_pos_left h.se (mul_pos (mul_pos h.J0 h.d0) h0)
    have b3 := mul_lt_mul_of_pos_left h.di (mul_pos h.J0 h0)
    linarith
  have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (sub_pos.2 h.J1).le
  linear_combination this - J * h.ew

/-- `K > 0` in the letter `h`. -/
theorem Core.row3 : c ^ 2 * A ≤ J * (c - J * (1 - H)) := by
  by_contra! q
  have h0 := mul_pos h.J0 h.h0
  have r : J * (1 - H) < c * (s + δ) := by linarith [h.Jh, h.wr]
  have s1 := h.s1
  have r1 : 0 < c - J * (1 - H) := by linarith [mul_pos h.c0 s1]
  have a1 := mul_lt_mul_of_pos_left q (mul_pos h.d0 s1)
  have a2 := mul_lt_mul_of_pos_left h.K (mul_pos (pow_pos h.c0 2) s1)
  have a3 := mul_le_mul_of_nonneg_right h.I5 r1.le
  have a4 : 0 < J * (1 - H) * (c * (s + δ) - J * (1 - H) + c * i * (1 - (s + δ))) :=
    mul_pos h0 (add_pos (sub_pos.2 r) (mul_pos (mul_pos h.c0 h.i0) s1))
  linarith

theorem Core.g0 : 0 < 1 - k - c * μ := by
  refine pos_of_mul_pos_right (a := c) ?_ h.c0.le
  linarith [h.row3, mul_lt_mul_of_pos_left h.A4 h.c0, mul_pos h.J0 (mul_pos h.J0 h.h0)]

/-- An upper bound of `X = A - μ + s`. -/
theorem Core.Xle : c ^ 2 * (A - μ + s) ≤ c * (1 - k - c * μ) + c * w - J * (w + c * δ) := by
  linear_combination h.row3 + (-J) * h.Jh - c * h.hw

theorem Core.X0 : 0 < A - μ + s := by
  refine pos_of_mul_pos_right (a := c) ?_ h.c0.le
  linarith [h.A4, h.w0, h.hw]

theorem Core.row5 : c ^ 2 * w * (1 - s + w) ≤ (1 - c) * (J + c * e - (1 - k - c * μ) - w) * (c * (1 - k - c * μ) + c * w - J * (w + c * δ)) := by
  have ν : 0 < e + μ - s := by linarith [h.e0, h.up, h.δ0]
  have a := mul_le_mul_of_nonneg_left h.Xle (mul_pos (sub_pos.2 h.c1) (mul_pos h.c0 ν)).le
  have b := mul_le_mul_of_nonneg_left h.st1 (pow_pos h.c0 2).le
  have e' : J + c * e - (1 - k - c * μ) - w = c * (e + μ - s) := by linear_combination (-1 : ℝ) * h.hw
  rw [e']
  linarith

theorem Core.row6 : (1 - k - c * μ) * (1 - (s + δ)) * (1 - J) ≤ (1 - μ) * (J * (c * s - w) + (s + δ) * (J * k + (c + k) * (c + k - 1)) - (1 - J) * (w + c * δ)) := by
  linear_combination h.pent + (1 - μ) * J * h.hw + (1 - J) * (1 - μ) * h.hw

theorem Core.R1 : 1 ≤ R := by
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h.J1)
  linarith [h.hR, h.w0]
theorem Core.t0 : 0 < t := by
  refine pos_of_mul_pos_right (a := J * (1 - μ)) ?_ (mul_pos h.J0 (sub_pos.2 h.μ1)).le
  rw [h.ht]; linarith [h.ck]

/-- The first witness fails, in the letter `Y = A - μ + e + s0`. -/
theorem Core.row7 {u l : ℝ} (hu : u * s = δ) (hl : l * (J * (1 - μ)) = (1 - k - c * μ) * (1 - (s + δ))) :
    l * (1 - (s + δ)) ≤ (u * R + δ * t) * (1 - (s + δ) + (A - μ + e + (s + δ))) + (R * (1 + u) - H) * (A - μ + e + (s + δ)) := by
  have s0 := h.s0
  have s1 := h.s1
  have R1 := h.R1
  have t0 := h.t0
  have u0 : 0 < u := pos_of_mul_pos_left (hu ▸ h.δ0) s0.le
  have Y0 : 0 < A - μ + e + (s + δ) := by linarith [h.X0, h.e0, h.δ0]
  have V0 : 0 ≤ R * (1 + u) - H := by nlinarith [h.h0]
  have l0 : 0 < l := pos_of_mul_pos_left (hl ▸ mul_pos h.g0 s1) (mul_pos h.J0 (sub_pos.2 h.μ1)).le
  have q0 : 0 ≤ u * R + δ * t := (add_pos (mul_pos u0 (by linarith)) (mul_pos h.δ0 t0)).le
  have hB : H - (μ - (s + δ)) * t = l := by
    refine mul_right_cancel₀ (mul_pos h.J0 (sub_pos.2 h.μ1)).ne' ?_
    rw [hl]; linear_combination (1 - μ) * h.e1 - (μ - (s + δ)) * h.ht
  have hA : δ * R / s = u * R := by rw [← hu]; field_simp
  have hA' : R * (s + δ) / s = R * (1 + u) := by rw [← hu]; field_simp
  have nw := h.nw
  rw [hA, hA'] at nw
  rcases le_or_gt l (u * R + δ * t) with q | q
  · linarith [mul_le_mul_of_nonneg_right q s1.le, mul_nonneg q0 Y0.le, mul_nonneg V0 Y0.le]
  have A0 : 0 < H - u * R := by linarith [mul_pos (sub_pos.2 h.up) t0, mul_pos h.δ0 t0]
  have m := nw A0
  obtain ⟨n, hn⟩ : ∃ n, n = (1 + d - f) / i := ⟨_, rfl⟩
  rw [← hn] at m
  have hn' : n * i = 1 + d - f := by rw [hn]; exact div_mul_cancel₀ _ h.i0.ne'
  have nY : H * (A - μ + e + (s + δ) + (1 - (s + δ))) ≤ n * (A - μ + e + (s + δ)) := by
    refine le_of_mul_le_mul_right ?_ h.i0
    have P := h.P
    have : i * H ≤ d * (A - μ + e + (s + δ)) := by linarith [h.e2]
    have := mul_le_mul_of_nonneg_right this s1.le
    linear_combination this - (A - μ + e + (s + δ)) * hn' + (A - μ + e + (s + δ)) * h.e2
  have m2 : n * (l - (u * R + δ * t)) ≤ H * (R * (1 + u) - H + l) := by
    have a1 : (H - u * R) * (R * (1 + u) - H + l) ≤ H * (R * (1 + u) - H + l) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_pos u0 (zero_lt_one.trans_le R1)]) (by linarith)
    have e1 : H - u * R + s * t - μ * t = l - (u * R + δ * t) := by linear_combination hB
    have e2 : R * (1 + u) + (s + δ) * t - μ * t = R * (1 + u) - H + l := by linear_combination hB
    rw [e1, e2] at m
    exact m.trans a1
  have m3 := mul_le_mul_of_nonneg_right m2 Y0.le
  have m4 := mul_le_mul_of_nonneg_right nY (sub_pos.2 q).le
  have m5 : H * ((A - μ + e + (s + δ) + (1 - (s + δ))) * (l - (u * R + δ * t))) ≤ H * ((R * (1 + u) - H + l) * (A - μ + e + (s + δ))) := by linarith
  have := le_of_mul_le_mul_left m5 h.H0
  linarith

/-- **The class gives the system.** -/
theorem Core.gap {p u g : ℝ} (hp : p * s = w) (hu : u * s = δ) (hg : c * g = 1 - k - c * μ) :
    Gap (1 - J) (1 - c) s u p g e J c (c + k - 1) (g + (s * (p * (c - J) - c * J * u)) / c ^ 2 + e + s * u) := by
  have s0 := h.s0
  have c0 := h.c0
  have J0 := h.J0
  have es : s * (1 + u) = s + δ := by linear_combination hu
  have eh : s * (p + c * u) = J * (1 - H) := by rw [h.Jh]; linear_combination hp + c * hu
  have eY : c ^ 2 * (g + (s * (p * (c - J) - c * J * u)) / c ^ 2 + e + s * u - e - s * u) = c ^ 2 * g + s * (p * (c - J) - c * J * u) := by field_simp; ring
  have em : c + k - 1 + c * g = c * (1 - μ) := by linear_combination hg
  have gr : e * (1 - c * (s * (1 + u))) < J * (s * (1 + u)) := by rw [es]; linarith [h.gr]
  have s1 := h.s1
  have u0 : 0 < u := pos_of_mul_pos_left (hu ▸ h.δ0) s0.le
  have cs : 0 < 1 - c * (s + δ) := by nlinarith [h.c1]
  have m1 := sub_pos.2 h.μ1
  refine ⟨by ring, by ring, ?_, eY, sub_pos.2 h.J1, sub_pos.2 h.c1, s0, u0, pos_of_mul_pos_left (hp ▸ h.w0) s0.le,
    pos_of_mul_pos_right (hg ▸ h.g0) c0.le, by linarith [h.ck], by linarith [h.Jc], h.se, ?_, gr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 : ℝ) * hp - h.hw
  · refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
    rw [es] at gr
    have := mul_lt_mul_of_pos_right h.se cs
    linear_combination this + gr - (J + c * s) * hu
  · refine le_of_mul_le_mul_left ?_ s0
    rw [eh]
    linear_combination J * h.row2 + J ^ 2 * hp.symm + (1 - J) * c * J * hu
  · refine le_of_mul_le_mul_left ?_ s0
    have := h.st2
    rw [← hp] at this
    linarith
  · have := h.row5
    rw [← hp, ← hu, ← hg] at this
    linarith
  · rw [es]; linarith [mul_lt_mul_of_pos_left h.up c0]
  · have := mul_le_mul_of_nonneg_left h.row6 c0.le
    rw [em, es]
    rw [← hg, ← hp, ← hu] at this
    rw [← hu]
    linear_combination this
  · obtain ⟨l, hl⟩ : ∃ l, l * (J * (1 - μ)) = (1 - k - c * μ) * (1 - (s + δ)) := ⟨_, div_mul_cancel₀ _ (mul_pos J0 m1).ne'⟩
    have r := h.row7 hu hl
    obtain ⟨Y, hY⟩ : ∃ Y, Y = g + (s * (p * (c - J) - c * J * u)) / c ^ 2 + e + s * u := ⟨_, rfl⟩
    rw [← hY] at eY ⊢
    have YY : A - μ + e + (s + δ) ≤ Y := by
      refine le_of_mul_le_mul_left ?_ (pow_pos c0 2)
      have := h.Xle
      rw [← hg, ← hp, ← hu] at this
      rw [← hu]
      linear_combination this - eY
    have R0 : 0 < R := zero_lt_one.trans_le h.R1
    have V0 : 0 ≤ R * (1 + u) - H := by nlinarith [h.h0, h.R1]
    have q0 : 0 ≤ u * R + δ * t := (add_pos (mul_pos u0 R0) (mul_pos h.δ0 h.t0)).le
    have r' : l * (1 - (s + δ)) ≤ (u * R + δ * t) * (1 - (s + δ) + Y) + (R * (1 + u) - H) * Y := by
      linarith [mul_le_mul_of_nonneg_left YY q0, mul_le_mul_of_nonneg_left YY V0]
    have r2 := mul_le_mul_of_nonneg_left r' (mul_pos (mul_pos c0 (sub_pos.2 h.J1)) (mul_pos J0 m1)).le
    rw [em, es, mul_assoc (1 - J) s, eh]
    have hR := h.hR
    rw [← hp] at hR
    have L1 : c ^ 2 * g * (1 - (s + δ)) ^ 2 * (1 - J) = c * (1 - J) * (J * (1 - μ)) * (l * (1 - (s + δ))) := by
      linear_combination c * (1 - (s + δ)) ^ 2 * (1 - J) * hg - c * (1 - J) * (1 - (s + δ)) * hl
    rw [L1]
    refine r2.trans (le_of_eq ?_)
    rw [← h.ht, ← hR, ← hu]
    linear_combination (0 : ℝ) * hu

end

/-- lower bound of the coefficient of `y` -/
theorem cY {x y r u p q : ℝ} (r0 : 0 ≤ r) (rx : r ≤ x) (hx : x ≤ 31 / 200) (y0 : 0 ≤ y) (hy : y ≤ 81 / 1000) (u0 : 0 ≤ u) (u1 : u ≤ 1) (xu : x * u ≤ y) (p0 : 0 ≤ p) (py : p ≤ y)
    (q0 : 0 ≤ q) (qx : q ≤ x * y) :
    1 - x - 4 * y - u * y ≤ -p + q^2*(3 - x) + 4*q + r^2*(u + 1)*(2*u*x - 2*u + x - y + 1) + r*(p*u*x + p*x + 2*q*u^2*x - 2*q*u^2 + 2*q*u*x - 2*q*u*y + 2*q*u - 2*q*y + 4*q - 2*u^2*x^2 - u^2*x*y + 3*u^2*x + u^2*y - u^2 - 3*u*x^2 - u*x*y + 5*u*x + 2*u*y^2 - 3*u*y - x^2 + x + 2*y^2 - 4*y + 2) + u^2*x*(x - 1)*(-2*q + y - 1) + u*(-p*x^2 - q^2*x - q^2*y + 3*q^2 - 2*q*x^2 + 3*q*x + 2*q*y^2 - 5*q*y + 3*q - y^3 + 2*y^2 - y) - x - y^3 + y^2*(2*q - x + 3) + y*(-p*x + p - q^2 - 5*q + 2*x - 3) + 1 := by
  have x0 : 0 ≤ x := r0.trans rx
  have ru : r * u ≤ y := (mul_le_mul_of_nonneg_right rx u0).trans xu
  have uu : u ^ 2 ≤ 1 := pow_le_one₀ u0 u1
  -- the terms with `r`
  have R : 0 ≤ r^2*(u + 1)*(2*u*x - 2*u + x - y + 1) + r*(p*u*x + p*x + 2*q*u^2*x - 2*q*u^2 + 2*q*u*x - 2*q*u*y + 2*q*u - 2*q*y + 4*q - 2*u^2*x^2 - u^2*x*y + 3*u^2*x + u^2*y - u^2 - 3*u*x^2 - u*x*y + 5*u*x + 2*u*y^2 - 3*u*y - x^2 + x + 2*y^2 - 4*y + 2) := by
    have a1 : 0 ≤ p*u*x + p*x := by positivity
    have a2 : 0 ≤ q * (2*u^2*x + 2*u*x + 2 * u * (1 - u) + 2 * (1 - u * y) + 2 * (1 - y)) := by
      refine mul_nonneg q0 ?_
      have : 0 ≤ u * (1 - u) := mul_nonneg u0 (by linarith)
      have : u * y ≤ 1 * y := mul_le_mul_of_nonneg_right u1 y0
      have : 0 ≤ u ^ 2 * x := by positivity
      have : 0 ≤ u * x := by positivity
      linarith
    have a3 : 0 ≤ u^2 * (x * (3 - 2 * x - y) + y) := mul_nonneg (sq_nonneg u) (add_nonneg (mul_nonneg x0 (by linarith)) y0)
    have a4 : 0 ≤ u * (x * (5 - 3 * x - y)) := mul_nonneg u0 (mul_nonneg x0 (by linarith))
    have a5 : u * y ≤ 1 * y := mul_le_mul_of_nonneg_right u1 y0
    have a6 : 0 ≤ x * (1 - x) := mul_nonneg x0 (by linarith)
    have a7 : r * u * (u + 1) * (2 * (1 - x)) ≤ y * 2 * 2 := by
      refine mul_le_mul (mul_le_mul ru (by linarith) (by linarith) y0) (by linarith) (by linarith) (by linarith)
    have a8 : 0 ≤ r * (u + 1) * (x - y + 1) := mul_nonneg (mul_nonneg r0 (by linarith)) (by linarith)
    have a9 : 0 ≤ u * y ^ 2 := by positivity
    have : 0 ≤ r * (r*(u + 1)*(2*u*x - 2*u + x - y + 1) + (p*u*x + p*x + 2*q*u^2*x - 2*q*u^2 + 2*q*u*x - 2*q*u*y + 2*q*u - 2*q*y + 4*q - 2*u^2*x^2 - u^2*x*y + 3*u^2*x + u^2*y - u^2 - 3*u*x^2 - u*x*y + 5*u*x + 2*u*y^2 - 3*u*y - x^2 + x + 2*y^2 - 4*y + 2)) := by
      refine mul_nonneg r0 ?_
      linarith [sq_nonneg y]
    linarith
  have q1 : q ≤ 1 / 50 := qx.trans ((mul_le_mul hx hy y0 (by norm_num)).trans (by norm_num))
  have b1 : 0 ≤ u ^ 2 * (x * ((1 - x) * (1 - y + 2 * q))) := mul_nonneg (sq_nonneg u) (mul_nonneg x0 (mul_nonneg (by linarith) (by linarith)))
  have b2 : 0 ≤ u * (q * (3 - 2 * x ^ 2 - 5 * y + 3 * q - q * x - q * y) + 3 * q * x + 2 * q * y ^ 2) := by
    refine mul_nonneg u0 (add_nonneg (add_nonneg (mul_nonneg q0 ?_) (by positivity)) (by positivity))
    have : x ^ 2 ≤ 1 / 10 := by nlinarith
    have : q * x ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) q0
    have : q * y ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) q0
    linarith
  have b3 : 0 ≤ u * (y ^ 2 * (2 - y) - p * x ^ 2) + (y ^ 2 * (3 - x - y + 2 * q) + y * (p * (1 - x)) + 2 * x * y) := by
    have e1 : 0 ≤ u * (y ^ 2 * (2 - y)) := mul_nonneg u0 (mul_nonneg (sq_nonneg y) (by linarith))
    have e2 : u * (p * x ^ 2) ≤ 1 * (y * x) := by
      refine mul_le_mul u1 ?_ (by positivity) zero_le_one
      exact mul_le_mul py (by nlinarith) (sq_nonneg x) y0
    have e3 : 0 ≤ y ^ 2 * (3 - x - y + 2 * q) := mul_nonneg (sq_nonneg y) (by linarith)
    have e4 : 0 ≤ y * (p * (1 - x)) := mul_nonneg y0 (mul_nonneg p0 (by linarith))
    have e5 : 0 ≤ y * x := by positivity
    linarith
  have b4 : 0 ≤ q * (4 - 5 * y - y * q) := by
    refine mul_nonneg q0 ?_
    have : y * q ≤ 1 * q := mul_le_mul_of_nonneg_right (by linarith) q0
    linarith
  have b5 : 0 ≤ q ^ 2 * (3 - x) := mul_nonneg (sq_nonneg q) (by linarith)
  linarith

/-- lower bound of the terms with `p` and `q` -/
theorem cPQ {x y r u p q : ℝ} (r0 : 0 ≤ r) (rx : r ≤ x) (hx : x ≤ 31 / 200) (y0 : 0 ≤ y) (hy : y ≤ 81 / 1000) (u0 : 0 ≤ u) (u1 : u ≤ 1) (p0 : 0 ≤ p) (py : p ≤ y)
    (q0 : 0 ≤ q) (qx : q ≤ x * y) (hq : (1 - y) * q = p * (x - r)) :
    -(y * (x ^ 2 + 2 * x * y + 11 / 5 * (x * r) * (1 + u) + 11 / 2 * (x ^ 2 * u))) ≤ p * (q*(1 - x) + r*(-u*x^2 + u*x - u - x^2) + u*x*(x^2 - x + 1) + x*(x^2 - x + 1)) +
      q * (q^2*(x - 1) + q*(-x^2 + 2*x - 2) - r^2*(u + 1)*(2*u - 1)*(x - 1) + r*(u + 1)*(-q*u*x + q*u + 2*q*x - 2*q + 3*u*x^2 - 5*u*x + 2*u - x^2 + x - 2) - u^2*x*(x - 1)*(-q + x - 2) + u*(q^2*x - q^2 + q*x - 2*q - x^3 + 3*x^2 - 3*x) - 1) := by
  have x0 : 0 ≤ x := r0.trans rx
  have q1 : q ≤ 1 / 50 := qx.trans ((mul_le_mul hx hy y0 (by norm_num)).trans (by norm_num))
  have u2 : u ^ 2 ≤ u := by nlinarith
  -- the coefficient of `q`
  have E : -(1 + 5 * q + 2 * r * (1 + u) + 5 * (x * u)) ≤ q^2*(x - 1) + q*(-x^2 + 2*x - 2) - r^2*(u + 1)*(2*u - 1)*(x - 1) + r*(u + 1)*(-q*u*x + q*u + 2*q*x - 2*q + 3*u*x^2 - 5*u*x + 2*u - x^2 + x - 2) - u^2*x*(x - 1)*(-q + x - 2) + u*(q^2*x - q^2 + q*x - 2*q - x^3 + 3*x^2 - 3*x) - 1 := by
    have c1 : q ^ 2 * (1 - x) ≤ q * (1 / 50) := by
      have : q ^ 2 * (1 - x) ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)
      have : q * q ≤ q * (1 / 50) := mul_le_mul_of_nonneg_left q1 q0
      linarith
    have c2 : q * x ^ 2 ≤ q * (1 / 10) := mul_le_mul_of_nonneg_left (by nlinarith) q0
    have c4 : r * (u + 1) * (r * (1 - x)) ≤ r * (u + 1) * (x * (1 - x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rx (by linarith)) (mul_nonneg r0 (by linarith))
    have c3 : 0 ≤ r * (u + 1) * (q * (u * (1 - x)) + 2 * q * x + 3 * u * x ^ 2 + u * (2 - 5 * x) + r * (1 - x) * (2 * u)) :=
      mul_nonneg (mul_nonneg r0 (by linarith)) (by
        have := mul_nonneg q0 (mul_nonneg u0 (show 0 ≤ 1 - x by linarith))
        have := mul_nonneg u0 (show 0 ≤ 2 - 5 * x by linarith)
        have := mul_nonneg (mul_nonneg r0 (show 0 ≤ 1 - x by linarith)) (show 0 ≤ 2 * u by linarith)
        have : 0 ≤ u * x ^ 2 := by positivity
        have : 0 ≤ q * x := by positivity
        linarith)
    have c5 : r * (u + 1) * q ≤ 31 / 200 * 2 * q := mul_le_mul_of_nonneg_right (mul_le_mul (rx.trans hx) (by linarith) (by linarith) (by norm_num)) q0
    have c6 : u ^ 2 * (x * ((1 - x) * (q - x + 2))) ≤ u * (x * (2 + q)) := by
      refine mul_le_mul u2 (mul_le_mul_of_nonneg_left ?_ x0) (mul_nonneg x0 (mul_nonneg (by linarith) (by linarith))) u0
      nlinarith [mul_nonneg x0 q0, mul_nonneg x0 x0]
    have c7 : u * (x * q) ≤ 1 * (31 / 200 * q) := mul_le_mul u1 (mul_le_mul_of_nonneg_right hx q0) (by positivity) zero_le_one
    have c8 : u * (q ^ 2 * (1 - x) + q * (2 - x)) ≤ 1 * (q * (1 / 50) + q * 2) := by
      refine mul_le_mul u1 ?_ (add_nonneg (mul_nonneg (sq_nonneg q) (by linarith)) (mul_nonneg q0 (by linarith))) zero_le_one
      linarith [mul_nonneg q0 x0]
    have c9 : 0 ≤ u * (x ^ 2 * (3 - x)) := mul_nonneg u0 (mul_nonneg (sq_nonneg x) (by linarith))
    have c10 : 0 ≤ q * x := by positivity
    linarith
  have E' := mul_le_mul_of_nonneg_left E q0
  have P : p * (x - x ^ 2 - r * u) ≤ p * (q*(1 - x) + r*(-u*x^2 + u*x - u - x^2) + u*x*(x^2 - x + 1) + x*(x^2 - x + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ p0
    have d1 : r * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right rx (sq_nonneg x)
    have d2 : r * (u * x ^ 2) ≤ x * (u * x ^ 2) := mul_le_mul_of_nonneg_right rx (by positivity)
    have d3 : 0 ≤ q * (1 - x) := mul_nonneg q0 (by linarith)
    have d4 : 0 ≤ u * (x * (1 - x)) := mul_nonneg u0 (mul_nonneg x0 (by linarith))
    have d5 : 0 ≤ r * (u * x) := by positivity
    linarith
  have F1 : p * (r * u) ≤ p * r := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right r0 u1) p0
  have F2 : p * x ^ 2 ≤ y * x ^ 2 := mul_le_mul_of_nonneg_right py (sq_nonneg x)
  have F3 : q * (y + 5 * q + 2 * r * (1 + u) + 5 * (x * u)) ≤ x * y * (y + 5 * q + 2 * r * (1 + u) + 5 * (x * u)) := mul_le_mul_of_nonneg_right qx (by positivity)
  have F4 : x * y * (5 * q) ≤ x * y * (31 / 40 * y) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hx y0]
  have F5 : 0 ≤ x * y * (r * (1 + u)) := by positivity
  have F6 : 0 ≤ x * y * (x * u) := by positivity
  have F7 : 0 ≤ x * y * y := by positivity
  linarith

/-- the last inequality if `y ≤ 5 / 2 x r` -/
theorem lastA {x r : ℝ} (r0 : 0 < r) (rx : r ≤ x) (hx : x ≤ 31 / 200) :
    0 < x * (1 + 2 * x - x * r) * (1 - x - 3 * x ^ 2 - 11 / 5 * x * r * (1 + 5 / 2 * r) - 55 / 4 * x ^ 2 * r - (4 + 5 / 2 * r) * (5 / 2 * x * r)) +
      r * ((1 - x) * (1 - 3 * x + x ^ 2 - 5 * r * x) + r * (2 - 5 * x)) - x * (1 - x + r) := by
  have x0 : 0 < x := r0.trans_le rx
  have a1 : x * r ≤ x * (31 / 200) := mul_le_mul_of_nonneg_left (rx.trans hx) x0.le
  have a2 : x * r * r ≤ x * r * (31 / 200) := mul_le_mul_of_nonneg_left (rx.trans hx) (by positivity)
  have a3 : x * x ≤ x * (31 / 200) := mul_le_mul_of_nonneg_left hx x0.le
  have a4 : x ^ 2 * r ≤ x * r * (31 / 200) := by nlinarith [mul_pos x0 r0]
  have a5 := mul_pos x0 r0
  have K : 1 - x - 3 * x ^ 2 - 81 / 5 * (x * r) ≤ 1 - x - 3 * x ^ 2 - 11 / 5 * x * r * (1 + 5 / 2 * r) - 55 / 4 * x ^ 2 * r - (4 + 5 / 2 * r) * (5 / 2 * x * r) := by
    linarith
  have K2 := mul_le_mul_of_nonneg_left K (show 0 ≤ x * (1 + 2 * x - x * r) from mul_nonneg x0.le (by linarith))
  nlinarith [mul_pos x0 r0, mul_nonneg x0.le (sub_nonneg.2 rx), mul_nonneg r0.le (sub_nonneg.2 hx), mul_nonneg (mul_pos x0 r0).le (sub_nonneg.2 hx), mul_nonneg (mul_pos x0 x0).le (sub_nonneg.2 hx),
    mul_nonneg (mul_pos x0 r0).le (sub_nonneg.2 rx), mul_nonneg (mul_pos x0 (mul_pos x0 r0)).le (sub_nonneg.2 hx)]

/-- the last inequality if `5 / 2 x r ≤ y` -/
theorem lastB {x r y : ℝ} (r0 : 0 < r) (rx : r ≤ x) (hx : x ≤ 31 / 200) (y0 : 0 ≤ y) (hy : y ≤ 81 / 1000) :
    0 < 5 / 2 * x * (1 - x - x ^ 2 - 11 / 5 * x * r - 11 / 5 * r * y - 15 / 2 * x * y - 4 * y) + r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * y) + r * (2 - 5 * x) - 5 / 2 * x * y) -
      x * (1 - x + r) := by
  have x0 : 0 < x := r0.trans_le rx
  have b1 : 4 * y + 11 / 5 * r * y + 15 / 2 * x * y ≤ 324 / 1000 + (97 / 10) * x * (81 / 1000) := by
    nlinarith [mul_nonneg y0 (sub_nonneg.2 rx), mul_nonneg x0.le (sub_nonneg.2 hy)]
  have b2 := mul_le_mul_of_nonneg_left b1 x0.le
  have b3 : (1 - x) * (1 - 3 * x + x ^ 2 - 2 * (81 / 1000)) - 5 / 2 * x * (81 / 1000) ≤ (1 - x) * (1 - 3 * x + x ^ 2 - 2 * y) - 5 / 2 * x * y := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (sub_nonneg.2 hy), mul_nonneg x0.le (sub_nonneg.2 hy)]
  have b4 := mul_le_mul_of_nonneg_left b3 r0.le
  nlinarith [mul_pos x0 r0, mul_nonneg x0.le (sub_nonneg.2 rx), mul_nonneg r0.le (sub_nonneg.2 hx), mul_nonneg (mul_pos x0 r0).le (sub_nonneg.2 hx), mul_nonneg x0.le (sub_nonneg.2 hx),
    mul_nonneg (mul_pos x0 x0).le (sub_nonneg.2 hx), mul_nonneg (mul_pos x0 r0).le (sub_nonneg.2 rx), sq_nonneg (r - x)]

/-- The row `r6` at the least `g` cannot hold. `r = x - c s`, `q = p s`. -/
theorem row_pos {x y r u p q : ℝ} (r0 : 0 < r) (rx : r ≤ x) (hx : x ≤ 31 / 200) (y0 : 0 < y) (yx : y ≤ x) (hy : y ≤ 81 / 1000) (hu : r < u * (1 - r))
    (p0 : 0 ≤ p) (py : p ≤ (1 - y) * y) (q0 : 0 ≤ q) (hq : (1 - y) * q = p * (x - r)) (h2 : x * (1 - y) * u * (1 - r) ≤ p * (1 - 2 * x + x * r)) :
    ((1 - y) * (x - y) + (1 - x) * (q + (x - r) * u)) * ((1 - x) * (1 - y) - p - x * (1 - y) * u + (1 + u) * ((1 - x) * (r + q) + (r - y + q) * (1 + r - y + q))) <
      ((1 - y) ^ 2 + (1 - y) * (1 - x) * u - p * (x - y)) * x * (1 - y - (x - r) * (1 + u)) := by
  have x0 : 0 < x := r0.trans_le rx
  have c0 : 0 < 1 - y := by linarith
  have r1 : 0 < 1 - r := by linarith
  have u0 : 0 < u := pos_of_mul_pos_left (r0.trans hu) r1.le
  have xr : 0 < x * r := mul_pos x0 r0
  have xr1 : x * r ≤ 31 / 200 * r := mul_le_mul_of_nonneg_right hx r0.le
  have ur : r ≤ u := by linarith [mul_pos u0 r0]
  have M0 : 0 < 1 - 2 * x + x * r := by linarith
  have yM : x * u * (1 - r) ≤ y * (1 - 2 * x + x * r) := by
    refine le_of_mul_le_mul_left ?_ c0
    linarith [mul_le_mul_of_nonneg_right py M0.le]
  have xu : x * u ≤ y := by
    refine le_of_mul_le_mul_right ?_ r1
    have : y * (1 - 2 * x + x * r) ≤ y * (1 - r) := mul_le_mul_of_nonneg_left (by linarith) y0.le
    linarith
  have u1 : u ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ x0
    linarith
  have py' : p ≤ y := by linarith [mul_pos y0 y0]
  have qx : q ≤ x * y := by
    refine le_of_mul_le_mul_left ?_ c0
    have a1 := mul_le_mul_of_nonneg_right py (sub_nonneg.2 rx)
    have : 0 ≤ (1 - y) * y * r := by positivity
    linarith
  have a := mul_le_mul_of_nonneg_left (cY r0.le rx hx y0.le hy u0.le u1 xu p0 py' q0 qx) y0.le
  have b := cPQ r0.le rx hx y0.le hy u0.le u1 p0 py' q0 qx hq
  have U : u * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * u * x) + r * (2 - 5 * x))) ≤
      u * (-r^3*(u + 1)*(x - 1) + r^2*(2*u*x^2 - 4*u*x + 2*u + 2*x^2 - 5*x + 2) - r*(x - 1)*(u*x^2 - 2*u*x + x^2 - 3*x + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ u0.le
    have x1 : 0 ≤ 1 - x := by linarith
    have : 0 ≤ r ^ 3 * (u + 1) * (1 - x) := by positivity
    have : 0 ≤ r ^ 2 * (2 * u * (1 - x) ^ 2 + 2 * x ^ 2) := by positivity
    have : 0 ≤ r * (1 - x) * (u * x ^ 2) := by positivity
    linarith
  -- the lower bound
  have main : 0 < y * (1 - x - x ^ 2 - 2 * (x * y) - 11 / 5 * (x * r) * (1 + u) - 11 / 2 * (x ^ 2 * u) - 4 * y - u * y) +
      u * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * u * x) + r * (2 - 5 * x))) - r * (x * (1 - x + r)) := by
    have x1 : 0 < 1 - x := by linarith
    have s1 : 0 ≤ r * (2 - 5 * x) := mul_nonneg r0.le (by linarith)
    rcases le_total y (5 / 2 * (x * r)) with q' | q'
    · have u2 : u ≤ 5 / 2 * r := by
        refine le_of_mul_le_mul_left ?_ x0
        linarith
      have K0 : 0 ≤ 1 - x - 3 * x ^ 2 - 11 / 5 * x * r * (1 + 5 / 2 * r) - 55 / 4 * x ^ 2 * r - (4 + 5 / 2 * r) * (5 / 2 * x * r) := by
        have : x * r ≤ 31 / 200 * (31 / 200) := mul_le_mul hx (rx.trans hx) r0.le (by norm_num)
        have : x * r * r ≤ 31 / 200 * (31 / 200) * (31 / 200) := mul_le_mul this (rx.trans hx) r0.le (by norm_num)
        have : x * r * x ≤ 31 / 200 * (31 / 200) * (31 / 200) := mul_le_mul ‹x * r ≤ _› hx x0.le (by norm_num)
        have : x * x ≤ 31 / 200 * (31 / 200) := mul_le_mul hx hx x0.le (by norm_num)
        linarith
      have k1 : 1 - x - 3 * x ^ 2 - 11 / 5 * x * r * (1 + 5 / 2 * r) - 55 / 4 * x ^ 2 * r - (4 + 5 / 2 * r) * (5 / 2 * x * r) ≤
          1 - x - x ^ 2 - 2 * (x * y) - 11 / 5 * (x * r) * (1 + u) - 11 / 2 * (x ^ 2 * u) - 4 * y - u * y := by
        have := mul_le_mul_of_nonneg_left yx x0.le
        have := mul_le_mul_of_nonneg_left u2 xr.le
        have := mul_le_mul_of_nonneg_left u2 (sq_nonneg x)
        have := mul_le_mul u2 q' y0.le (by linarith)
        linarith
      have k2 : x * r * (1 + 2 * x - x * r) ≤ y := by
        have e1 : 0 < 1 + 2 * x - x * r := by linarith
        have e2 := mul_le_mul_of_nonneg_right yM e1.le
        have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.le x0.le) e1.le
        have e4 : 0 ≤ y * (2 * x - x * r) ^ 2 := by positivity
        linarith
      have k3 := mul_le_mul k2 k1 K0 y0.le
      have k4 : r * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 5 * r * x) + r * (2 - 5 * x))) ≤
          u * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * u * x) + r * (2 - 5 * x))) := by
        have e1 : (1 - x) * (1 - 3 * x + x ^ 2 - 5 * r * x) ≤ (1 - x) * (1 - 3 * x + x ^ 2 - 2 * u * x) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left u2 x0.le]) x1.le
        have e2 : 0 ≤ (1 - x) * (1 - 3 * x + x ^ 2 - 5 * r * x) := mul_nonneg x1.le (by linarith [sq_nonneg x])
        exact mul_le_mul ur (mul_le_mul_of_nonneg_left (by linarith) r0.le) (mul_nonneg r0.le (by linarith)) u0.le
      have := mul_pos r0 (lastA r0 rx hx)
      linarith
    · have B := mul_pos r0 (lastB r0 rx hx y0.le hy)
      have xy : x * y ≤ 31 / 200 * (81 / 1000) := mul_le_mul hx hy y0.le (by norm_num)
      have ry : r * y ≤ 31 / 200 * (81 / 1000) := mul_le_mul (rx.trans hx) hy y0.le (by norm_num)
      have xr2 : x * r ≤ 31 / 200 * (31 / 200) := mul_le_mul hx (rx.trans hx) r0.le (by norm_num)
      have x2 : x * x ≤ 31 / 200 * (31 / 200) := mul_le_mul hx hx x0.le (by norm_num)
      have uy : u * y ≤ 1 * y := mul_le_mul_of_nonneg_right u1 y0.le
      have k1 : 1 - x - x ^ 2 - 11 / 5 * x * r - 11 / 5 * r * y - 15 / 2 * x * y - 4 * y - u * y ≤
          1 - x - x ^ 2 - 2 * (x * y) - 11 / 5 * (x * r) * (1 + u) - 11 / 2 * (x ^ 2 * u) - 4 * y - u * y := by
        have := mul_le_mul_of_nonneg_left xu x0.le
        have := mul_le_mul_of_nonneg_left xu r0.le
        linarith
      have K0 : 0 ≤ 1 - x - x ^ 2 - 11 / 5 * x * r - 11 / 5 * r * y - 15 / 2 * x * y - 4 * y - u * y := by linarith
      have k3 := mul_le_mul q' k1 K0 y0.le
      have k4 : 0 ≤ (1 - x) * (1 - 3 * x + x ^ 2 - 2 * y) - 5 / 2 * x * y := by
        have : 21 / 25 * (37 / 100) ≤ (1 - x) * (1 - 3 * x + x ^ 2 - 2 * y) := mul_le_mul (by linarith) (by linarith [sq_nonneg x]) (by norm_num) x1.le
        linarith
      have k5 := mul_le_mul_of_nonneg_right ur (mul_nonneg r0.le (add_nonneg k4 s1))
      have k6 : u * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * y))) ≤ u * (r * ((1 - x) * (1 - 3 * x + x ^ 2 - 2 * u * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) x1.le) r0.le) u0.le
      linarith
  linarith

/-- **The last bound, `X ≤ s`** (that is `0 ≤ 1 + m - a`), follows from the rows `r1`, `r2`, `r4`, `r6` and the bounds of `x` and `y`. -/
theorem Gap.η {x y s u p g e J c z Y : ℝ} (h : Gap x y s u p g e J c z Y) (hx : x ≤ 155 / 1000) (hy : y ≤ 81 / 1000) :
    c ^ 2 * g + s * (p * (c - J) - c * J * u) ≤ c ^ 2 * s := by
  obtain ⟨hJ, hc, hz, -, x0, y0, s0, u0, p0, g0, z0, -, -, r1, -, r2, r4, -, rm, r6, -⟩ := h
  by_contra! q
  have c0 : 0 < c := by linarith
  have cg : 0 < c * g := mul_pos c0 g0
  have s1 : s < 1 := by
    refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
    linarith [mul_pos c0 (mul_pos s0 u0)]
  have pc : p ≤ c * y := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 s1)
    linarith [mul_pos p0 (mul_pos p0 s0)]
  have ps : p * s ≤ y := by
    have a1 : p * s ≤ c * y * 1 := mul_le_mul pc s1.le s0.le (by positivity)
    have : c * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith) y0.le
    linarith
  have r0 : 0 < x - c * s := by
    have := mul_pos p0 s0
    linarith
  have yx : y ≤ x := by
    have : 0 ≤ (c - p) * s := by
      refine mul_nonneg ?_ s0.le
      have : c * y ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) c0.le
      linarith
    linarith
  have key := row_pos (x := x) (y := y) (r := x - c * s) (u := u) (p := p) (q := p * s) r0 (by linarith [mul_pos c0 s0]) (by linarith) y0 yx hy
    (by rw [hJ] at r1; linarith) p0.le (by rw [← hc]; exact pc) (mul_pos p0 s0).le (by rw [← hc]; ring) (by
      rw [← hc]
      have e : x * c * u * (1 - (x - c * s)) = x * c * (J * u + s * (p + c * u)) - x * c * (s * p) := by rw [hJ]; ring
      rw [e]
      have : p * (1 - 2 * x + x * (x - c * s)) = J ^ 2 * p - x * c * (s * p) := by rw [hJ]; ring
      linarith)
  -- `B` is the last bracket of the row `r6`, `G` the least value of `c ^ 2 g`
  obtain ⟨B, hB⟩ : ∃ B, B = J * (c - p) + (1 + u) * (J * (z + y) + (c + z + y) * z) - x * (p + c * u) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = c ^ 2 + c * J * u - p * (x - y) := ⟨_, rfl⟩
  have e1 : (1 - y) * (x - y) + (1 - x) * (p * s + (x - (x - c * s)) * u) = c * z + s * G := by rw [hG, hz, hJ, hc]; ring
  have e2 : (1 - x) * (1 - y) - p - x * (1 - y) * u + (1 + u) * ((1 - x) * (x - c * s + p * s) + (x - c * s - y + p * s) * (1 + (x - c * s) - y + p * s)) = B := by
    rw [hB, hz, hJ, hc]; ring
  have e3 : ((1 - y) ^ 2 + (1 - y) * (1 - x) * u - p * (x - y)) * x * (1 - y - (x - (x - c * s)) * (1 + u)) = c * (G * x * (1 - s * (1 + u))) := by
    rw [hG, hJ, hc]; ring
  rw [e1, e2, e3] at key
  rw [← hB] at r6
  have q' : s * G < c ^ 2 * g := by
    have : s * G = c ^ 2 * s - s * (p * (c - J) - c * J * u) := by rw [hG, hJ, hc]; ring
    linarith
  have G0 : 0 < G := by
    have a1 : p * (x - y) ≤ c * y * 1 := mul_le_mul pc (by linarith) (sub_nonneg.2 yx) (by positivity)
    have a2 : 0 < c * (c - y) := mul_pos c0 (by linarith)
    have a3 : 0 < c * J * u := mul_pos (mul_pos c0 (by linarith)) u0
    rw [hG]; linarith
  have t0 : 0 < 1 - s * (1 + u) := by
    refine pos_of_mul_pos_right (a := c) ?_ c0.le
    linarith
  have B0 : 0 < B := by
    have a1 : 0 < c ^ 2 * g * (1 - s * (1 + u)) * x := by positivity
    exact pos_of_mul_pos_right (a := s * (z + c * g)) (a1.trans_le r6) (by positivity)
  have a1 := mul_le_mul_of_nonneg_left r6 G0.le
  have a2 := mul_lt_mul_of_pos_left key (mul_pos c0 g0)
  have a3 := mul_lt_mul_of_pos_left q' (mul_pos B0 z0)
  linarith

/-! ## What the bounds of the system give for the shape -/

/-- **The far point `f` is on the near side**: `f < 1`. The wall row, the first row of the star condition and `c < J + ...` (`y < x`) contradict `1 ≤ f`. -/
theorem Core.f_lt {J c k i d f H s δ A μ e w R t : ℝ} (h : Core J c k i d f H s δ A μ e w R t) (hJ : 169 / 200 ≤ J) (hc : 919 / 1000 ≤ c) (hs : s ≤ 229 / 10000)
    (hk : k ≤ 18 / 125) (hμ : 179 / 200 ≤ μ) (he : e ≤ 229 / 10000) (hA : A ≤ μ) : f < 1 := by
  by_contra! q
  have J0 := h.J0
  have c0 := h.c0
  have s0 := h.s0
  have k0 := h.k0
  have δ0 := h.δ0
  have w0 := h.w0
  have h0 := h.h0
  have x0 := sub_pos.2 h.J1
  have y0 := sub_pos.2 h.c1
  have X0 := h.X0
  have xy : 1 - c ≤ 1 - J := by linarith [h.hw, h.wr, h.ck]
  have T0 : 0 < δ + s * (1 - H) := add_pos δ0 (mul_pos s0 h0)
  have w1 : w ≤ c * (1 - c) * s := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 - s by linarith)
    linarith [h.st2, mul_pos w0 w0]
  have δ1 : δ ≤ s := by
    refine le_of_mul_le_mul_left ?_ (mul_pos x0 c0)
    have a1 := mul_le_mul_of_nonneg_left w1 J0.le
    have a2 : J * (c * (1 - c) * s) ≤ 1 * (c * (1 - c) * s) := mul_le_mul_of_nonneg_right h.J1.le (by positivity)
    have a3 := mul_le_mul_of_nonneg_right xy (mul_pos c0 s0).le
    linarith [h.row2, mul_pos (mul_pos x0 c0) (mul_pos s0 h0)]
  have H1 : 9 / 10 ≤ H := by
    have a1 : c * δ ≤ 1 * s := mul_le_mul h.c1.le δ1 δ0.le zero_le_one
    have a2 : c * s ≤ 1 * s := mul_le_mul_of_nonneg_right h.c1.le s0.le
    have a3 : (169 / 200) * (1 - H) ≤ J * (1 - H) := mul_le_mul_of_nonneg_right hJ h0.le
    linarith [h.Jh, h.wr]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (1 - e) * k - μ * (1 - J - c) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (A + e) * k := ⟨_, rfl⟩
  have Φ1 : 17 / 25 ≤ Φ := by
    have a1 : 0 ≤ (1 - e) * k := mul_nonneg (by linarith) k0.le
    have a2 : 179 / 200 * (191 / 250) ≤ μ * (J + c - 1) := mul_le_mul hμ (by linarith) (by norm_num) (by linarith)
    rw [hΦ]; linarith
  have A0 : 0 < A + e := by linarith [h.e0, h.up]
  have n0 : 0 < n := hn ▸ mul_pos A0 k0
  have n1 : n ≤ 3 / 20 := by
    have : (A + e) * k ≤ (103 / 100) * (18 / 125) := mul_le_mul (by linarith [h.μ1]) hk k0.le (by norm_num)
    rw [hn]; linarith
  have Φ0 : 0 < Φ := by linarith
  have wall := h.wall
  rw [← hΦ, ← hn] at wall
  -- the wall row without `i`
  have b1 : H * Φ * (A - μ + s) ≤ n * (δ + s * (1 - H)) := by
    refine le_of_mul_le_mul_left ?_ h.d0
    have a1 := mul_le_mul_of_nonneg_left wall h.H0.le
    have a2 := mul_nonneg (mul_nonneg h.H0.le Φ0.le) (sub_nonneg.2 q)
    have a3 := mul_nonneg n0.le (sub_nonneg.2 q)
    have a4 := mul_pos (mul_pos h.d0 (mul_pos h.H0 (add_pos Φ0 n0))) (sub_pos.2 h.se)
    linear_combination a1 + a2 + a3 + a4 + n * h.e2
  have ν0 : 0 < e + μ - s := by linarith [h.e0, h.up]
  have b2 : w * (1 - s) ≤ c * (1 - c) * ((e + μ - s) * (A - μ + s)) := by linarith [h.st1, mul_pos w0 w0]
  have b3 := mul_le_mul_of_nonneg_left b2 (mul_pos J0 (mul_pos h.H0 Φ0)).le
  have b4 := mul_le_mul_of_nonneg_left h.row2 (mul_pos (show 0 < 1 - s by linarith) (mul_pos h.H0 Φ0)).le
  have b5 := mul_le_mul_of_nonneg_left b1 (mul_pos J0 (mul_pos (mul_pos c0 y0) ν0)).le
  have b6 : (1 - J) * ((1 - s) * (H * Φ)) ≤ (1 - c) * (J * (e + μ - s) * n) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos c0 T0)
    linarith
  have b7 : J * (e + μ - s) * n ≤ 1 * (103 / 100) * (3 / 20) :=
    mul_le_mul (mul_le_mul h.J1.le (by linarith [h.μ1]) ν0.le zero_le_one) n1 n0.le (by norm_num)
  have b8 : 9 / 10 * (9 / 10 * (17 / 25)) ≤ (1 - s) * (H * Φ) :=
    mul_le_mul (by linarith) (mul_le_mul H1 Φ1 (by norm_num) h.H0.le) (by norm_num) (by linarith)
  have b9 := mul_le_mul_of_nonneg_left b8 x0.le
  have b10 := mul_le_mul_of_nonneg_left b7 y0.le
  linarith

/-- The two bounds of the slope `s4`. `v` is `(c + k - 1) / J`. -/
theorem slope {b m v : ℝ} (hb : 10000 / 229 ≤ b) (hm : 179 / 200 * b ≤ m) (mb : m ≤ b) (v0 : 0 ≤ v) (v1 : v ≤ 1 / 5) :
    100 / 103 * (1 - m / b) ≤ (b / m * (b + v) - b) / (1 + (b + v)) := by
  have b0 : 0 < b := by linarith
  have m0 : 0 < m := by linarith
  have q0 : 0 < 1 + (b + v) := by linarith
  have K1 : 1 ≤ b / m := (one_le_div m0).2 mb
  have K2 : b / m ≤ 447 / 400 := by rw [div_le_iff₀ m0]; linarith
  rw [le_div_iff₀ q0]
  have a1 : 1 + (b + v) ≤ 103 / 100 * b := by linarith
  have u0 : 0 ≤ 1 - m / b := sub_nonneg.2 ((div_le_one b0).2 mb)
  have a2 := mul_le_mul_of_nonneg_left a1 (mul_nonneg (show (0 : ℝ) ≤ 100 / 103 by norm_num) u0)
  have a3 : 100 / 103 * (1 - m / b) * (103 / 100 * b) = b - m := by field_simp
  have a4 : b / m * (b + v) - b = b / m * (b - m + v) := by field_simp; ring
  have a5 : 1 * (b - m + v) ≤ b / m * (b - m + v) := mul_le_mul_of_nonneg_right K1 (by linarith)
  linarith

/-- The ratio `(l4 - l3) / (l3 - l2)` is small. -/
theorem ratio {b m v k z : ℝ} (hb : 10000 / 229 ≤ b) (hm : 179 / 200 * b ≤ m) (m39 : 39 ≤ m) (v0 : 0 ≤ v) (v1 : v ≤ 1 / 5) (k0 : 0 < k) (hk : k ≤ 18 / 125)
    (hz : 191 / 250 + k ≤ z) : ((b + v) / (1 + (b + v)) - m / (1 + m)) / (m / (1 + m) - k / z) ≤ 1 / 100 := by
  have z0 : 0 < z := by linarith
  have q0 : 0 < 1 + (b + v) := by linarith
  have m1 : 0 < 1 + m := by linarith
  have a1 : k / z ≤ 1 / 5 := by rw [div_le_iff₀ z0]; linarith
  have a2 : 39 / 40 ≤ m / (1 + m) := by rw [le_div_iff₀ m1]; linarith
  have a3 : (b + v) / (1 + (b + v)) - m / (1 + m) ≤ 1 / 200 := by
    have : (b + v) / (1 + (b + v)) - m / (1 + m) = (b + v - m) / ((1 + (b + v)) * (1 + m)) := by field_simp; ring
    rw [this, div_le_iff₀ (mul_pos q0 m1)]
    have := mul_le_mul_of_nonneg_left (show 40 ≤ 1 + m by linarith) q0.le
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The bounds of the system give the shape inequalities.** -/
theorem near_of_bounds {N : Nums} (L : N.Label) {δ w R t p u g : ℝ}
    (h : Core N.J N.c N.k N.i N.d N.f N.H N.s1 δ ((N.a - 1) / N.b) (N.m / N.b) (1 / N.b) w R t) (hp : p * N.s1 = w) (hu : u * N.s1 = δ)
    (hg : N.c * g = 1 - N.k - N.c * (N.m / N.b)) (B : Bounds (1 - N.J) (1 - N.c) N.s1 p g (1 / N.b) N.J N.c (N.c + N.k - 1)) : ThinCorner.Near' N := by
  have b0 := L.b0
  have c0 := L.c0
  have J0 := L.J0
  have k0 := L.k0
  have m0 := L.m0
  have ck := h.ck
  have hJ : 169 / 200 ≤ N.J := by linarith [B.x1]
  have hc : 919 / 1000 ≤ N.c := by linarith [B.y1]
  have hk : N.k ≤ 18 / 125 := by linarith [B.k1]
  have hb : 10000 / 229 ≤ N.b := by
    have := B.e1
    rw [div_le_iff₀ b0] at this; linarith
  have hr : (N.c - p) * N.s1 = 1 - N.J - N.k := by linear_combination (-1 : ℝ) * hp - h.hw
  have hμ : 179 / 200 ≤ N.m / N.b := by
    refine le_of_mul_le_mul_left ?_ c0
    linarith [B.m1]
  have hm : 179 / 200 * N.b ≤ N.m := (le_div_iff₀ b0).1 hμ
  have mb : N.m ≤ N.b := (div_le_one b0).1 h.μ1.le
  have m39 : 39 ≤ N.m := by linarith
  -- `X ≤ s`, that is `a ≤ 1 + m`
  have Xs : (N.a - 1) / N.b ≤ N.m / N.b := by
    have a1 := h.Xle
    have a2 := (h.gap hp hu hg).η B.x1 B.y1
    rw [← hg, ← hp, ← hu] at a1
    have : N.c ^ 2 * ((N.a - 1) / N.b - N.m / N.b + N.s1) ≤ N.c ^ 2 * N.s1 := by linarith
    linarith [le_of_mul_le_mul_left this (pow_pos c0 2)]
  have η0 : N.a ≤ N.m + 1 := by linarith [(div_le_div_iff_of_pos_right b0).1 Xs]
  have X0 : N.m - N.b * N.s1 < N.a - 1 := by
    have := mul_pos b0 h.X0
    have e : N.b * ((N.a - 1) / N.b - N.m / N.b + N.s1) = N.a - 1 - N.m + N.b * N.s1 := by field_simp
    linarith
  have bs : N.b * N.s1 < 1 := by have := h.se; rw [lt_div_iff₀ b0] at this; linarith
  have a39 : 39 ≤ N.a := by linarith [mul_le_mul_of_nonneg_left B.s1 b0.le]
  have v0 : 0 ≤ (N.c + N.k - 1) / N.J := div_nonneg (by linarith) J0.le
  have v1 : (N.c + N.k - 1) / N.J ≤ 1 / 5 := by rw [div_le_iff₀ J0]; linarith [h.c1]
  have s4b := slope hb hm mb v0 v1
  have K1 : 1 ≤ N.b / N.m := (one_le_div m0).2 mb
  have th := ratio (z := N.k * (N.b / N.m) + N.J + N.c - 1 + N.k) hb hm m39 v0 v1 k0 hk (by linarith [mul_pos k0 (zero_lt_one.trans_le K1)])
  have r0 : 0 ≤ (1 - N.J - N.k) / N.c := div_nonneg (by linarith [h.wr, h.hw]) c0.le
  -- `(1 + m - a) / b ≥ r / c - g`
  have ηg : (1 - N.J - N.k) / N.c - g ≤ (1 + N.m - N.a) / N.b := by
    have e1 : (1 + N.m - N.a) / N.b = N.m / N.b - (N.a - 1) / N.b := by ring
    rw [e1, sub_le_iff_le_add, div_le_iff₀ c0]
    refine le_of_mul_le_mul_left ?_ c0
    have a1 := h.Xle
    rw [← hg] at a1
    linarith [mul_pos J0 (add_pos h.w0 (mul_pos c0 h.δ0)), mul_comm N.c w, congrArg (N.c * ·) h.hw]
  have g5 : 5 * g ≤ 1 - N.m / N.b := by
    refine le_of_mul_le_mul_left ?_ c0
    linarith [B.gq]
  have rm : (1 - N.J - N.k) / N.c ≤ 1 - N.m / N.b := by
    rw [div_le_iff₀ c0]
    linarith [B.rm]
  refine ⟨hJ, hc, a39, η0, by linarith, ?_, ?_, ?_, ?_⟩
  · have a1 : N.c * N.m + N.k * N.b = (1 - N.c * g) * N.b := by rw [hg]; field_simp; ring
    rw [a1]
    refine mul_le_mul_of_nonneg_right ?_ b0.le
    have : N.c * g ≤ N.c * (154 / 10000) := mul_le_mul_of_nonneg_left B.g1 c0.le
    linarith [h.c1]
  · rw [div_le_iff₀ c0]; linarith [B.r1]
  · exact (h.f_lt hJ hc B.s1 hk hμ B.e1 Xs).le
  · have := mul_le_mul_of_nonneg_right (add_le_add_right th (101 / 100)) r0
    simp only [ThinCorner.s4, ThinCorner.q, ThinCorner.l2, ThinCorner.l3, ThinCorner.l4]
    linarith

/-- **The class, outside the first witness and with the corner inside the far wall, is thin.** -/
theorem near_of_class {N : Nums} (L : N.Label) (F : N.LowFCorner) (C : N.CornerLeft) (W : ¬ N.SqueezeWindow)
    (I : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c))) : ThinCorner.Near' N :=
  have h := core_of_class L F C W I
  have hp := div_mul_cancel₀ (N.c * N.s1 - (1 - N.J - N.k)) L.s10.ne'
  have hu := div_mul_cancel₀ (N.s0 - N.s1) L.s10.ne'
  have hg := mul_div_cancel₀ (1 - N.k - N.c * (N.m / N.b)) L.c0.ne'
  near_of_bounds L h hp hu hg (gap_bounds (h.gap hp hu hg))

/-! ## The corner on the far wall -/

/-- **The second witness, with the corner on the far wall or beyond it**, with equality allowed. -/
theorem beyond_of_witness_le {N : Nums} (L : N.Label) (F : N.LowFCorner)
    (C : (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) ≤ 0) (W : N.FarRow) : N.Beyond := by
  obtain ⟨⟨A1, A2, A3, A4⟩, K, _, fd, Jc, _, _, _, bs, H0, ⟨ck, _, _⟩, P⟩ := F
  have mb := (L.m_lt_b A4 K fd ck.le H0).le
  dsimp only [Nums.FarRow] at W
  have b0 := L.b0
  have c0 := L.c0
  have J0 := L.J0
  have k0 := L.k0
  have ck0 := sub_pos.2 ck
  have l := sub_pos.2 L.L0
  have di := sub_pos.2 L.di
  have c1' : N.c < 1 := by assumption
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.K := ⟨_, div_mul_cancel₀ _ l.ne'⟩
  obtain ⟨M, hM⟩ : ∃ M, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ di.ne'⟩
  have eM : (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) = M := by rw [← hM, mul_div_cancel_right₀ _ di.ne']
  rw [eM] at W
  have M0 : M ≤ 0 := nonpos_of_mul_nonpos_left (hM ▸ P) di
  have G0 : 0 < G := pos_of_mul_pos_left (show 0 < G * (N.b * N.f - N.d * N.m) by rw [hG]; exact K) l.le
  have big := L.a_big A4
  have a1 : 1 < N.a := by linarith [L.mb]
  have am : N.m < N.a := by
    have h1 := mul_lt_mul_of_pos_right bs L.s10
    have h2 : N.m - N.b * N.s1 < N.a - 1 := big
    linarith [L.s11]
  obtain ⟨q, hq⟩ : ∃ q, q = (N.c + N.k - 1) / N.J := ⟨_, rfl⟩
  rw [← hq] at W
  have q0 : 0 < q := hq ▸ div_pos ck0 J0
  have eq : q * N.J = N.c + N.k - 1 := by rw [hq]; exact div_mul_cancel₀ _ J0.ne'
  -- the corner condition in `M`
  have C' : M * (N.b * N.J - (1 - N.c)) + (N.b * N.k + (N.a - N.m) * (1 - N.c)) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := N.i * N.b - N.d) ?_ di
    rw [← hM] at C
    linear_combination C
  have rest : 0 < N.b * N.k + (N.a - N.m) * (1 - N.c) := add_pos (mul_pos b0 k0) (mul_pos (sub_pos.2 am) (sub_pos.2 c1'))
  have bJ : 0 < N.b * N.J - (1 - N.c) := by
    by_contra! h
    linarith [mul_nonneg_of_nonpos_of_nonpos M0 h]
  have Mq : 0 < -M - q := by
    refine pos_of_mul_pos_left (b := N.b * N.J - (1 - N.c)) ?_ bJ.le
    refine pos_of_mul_pos_left (b := N.J) ?_ J0.le
    have h1 : 0 < (1 - N.c) * (N.b * N.J + (N.a - N.m) * N.J + (N.c + N.k - 1)) :=
      mul_pos (sub_pos.2 c1') (add_pos (add_pos (mul_pos b0 J0) (mul_pos (sub_pos.2 am) J0)) ck0)
    have h2 := mul_nonpos_of_nonpos_of_nonneg C' J0.le
    linear_combination h1 + h2 + (N.b * N.J - (1 - N.c)) * eq
  obtain ⟨X0, hX0⟩ : ∃ X, X = (N.b + N.a - N.m - M) / (N.b * (-M - q)) := ⟨_, rfl⟩
  rw [← hX0] at W
  have eX : X0 * (N.b * (-M - q)) = N.b + N.a - N.m - M := by rw [hX0]; exact div_mul_cancel₀ _ (mul_pos b0 Mq).ne'
  have bX : 1 < N.b * X0 := by
    refine lt_of_mul_lt_mul_right (a := -M - q) ?_ Mq.le
    linarith
  have X00 : 0 < X0 := pos_of_mul_pos_right (zero_lt_one.trans bX) b0.le
  have Xc : X0 * (1 - N.c) ≤ N.J := by
    refine le_of_mul_le_mul_left (a := N.b * (-M - q)) ?_ (mul_pos b0 Mq)
    have e : N.b * (-M - q) * (X0 * (1 - N.c)) = (N.b + N.a - N.m - M) * (1 - N.c) := by linear_combination (1 - N.c) * eX
    rw [e]
    linear_combination C' + N.b * eq
  have Z1 : 1 < 1 + q * X0 := by linarith [mul_pos q0 X00]
  have rbZ : N.m < N.b * (1 + q * X0) := by linarith [mul_lt_mul_of_pos_left Z1 b0]
  have rH : N.s0 < N.H * X0 + (1 + q * X0) := by
    have := L.s0_lt_one H0 ck.le
    linarith [mul_pos H0 X00]
  have rG : (N.m * G + 1 - N.a) / N.b < X0 + G * (1 + q * X0) := by
    have h1 : (N.m * G + 1 - N.a) / N.b < G := by
      rw [div_lt_iff₀ b0]; linarith [mul_le_mul_of_nonneg_right mb G0.le]
    linarith [mul_lt_mul_of_pos_left Z1 G0]
  -- the slope of the row with `k`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ * N.J = (N.J + N.c + N.k - 1) * (1 - N.c) := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have σ0 : 0 < σ := pos_of_mul_pos_left (hσ ▸ mul_pos (by linarith) (sub_pos.2 c1')) J0.le
  have rk : N.k * X0 + (1 - N.J - N.c) * (1 + q * X0) ≤ N.k := by
    have e : (N.k - (N.k * X0 + (1 - N.J - N.c) * (1 + q * X0))) * N.J = (N.J + N.c + N.k - 1) * (N.J - X0 * (1 - N.c)) := by
      linear_combination (-(1 - N.J - N.c) * X0) * eq
    have : 0 ≤ (N.J + N.c + N.k - 1) * (N.J - X0 * (1 - N.c)) := mul_nonneg (by linarith) (sub_nonneg.2 Xc)
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (e ▸ this) J0)
  have σk : N.k + (1 - N.J - N.c) * q = σ := by
    refine mul_right_cancel₀ J0.ne' ?_
    rw [hσ]; linear_combination (1 - N.J - N.c) * eq
  obtain ⟨κ, κ0, κM, κσ⟩ : ∃ κ, 0 < κ ∧ κ < -M - q ∧ κ < σ := ⟨min (-M - q) σ / 2, half_pos (lt_min Mq σ0),
    (half_lt_self (lt_min Mq σ0)).trans_le (min_le_left _ _), (half_lt_self (lt_min Mq σ0)).trans_le (min_le_right _ _)⟩
  have rv : M * X0 + (1 + q * X0) = (M + N.m - N.a) / N.b := by
    rw [eq_div_iff b0.ne']; linear_combination (-1 : ℝ) * eX
  -- the curve `X = X0 - e`, `Z = 1 + q X - κ e`
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun e => X0 - e := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun e => 1 + q * X e - κ * e := ⟨_, rfl⟩
  have X_0 : X 0 = X0 := by simp [hX]
  have Z_0 : Z 0 = 1 + q * X0 := by simp [hZ, X_0]
  have cX : ContinuousAt X 0 := by rw [hX]; fun_prop
  have cZ : ContinuousAt Z 0 := by rw [hZ]; fun_prop
  have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 1 < N.b * X e := eventually_lt_right continuousAt_const (by fun_prop) (by rw [X_0]; exact bX)
  have e2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), N.m < N.b * Z e := eventually_lt_right continuousAt_const (by fun_prop) (by rw [Z_0]; exact rbZ)
  have e3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), N.s0 < N.H * X e + Z e := eventually_lt_right continuousAt_const (by fun_prop) (by rw [X_0, Z_0]; exact rH)
  have e4 : ∀ᶠ e in 𝓝[>] (0 : ℝ), (N.m * G + 1 - N.a) / N.b < X e + G * Z e :=
    eventually_lt_right continuousAt_const (by fun_prop) (by rw [X_0, Z_0]; exact rG)
  have e6 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ((1 + N.m) / N.b - N.s1) * ((N.a - 1 - N.m) / N.b + (1 - N.J - N.k) / N.c) <
      (X e + Z e - (1 + N.m) / N.b) * (N.s1 - (1 - N.J - N.k) / N.c) :=
    eventually_lt_right continuousAt_const (by fun_prop) (by rw [X_0, Z_0]; exact W)
  have e0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ⟨h0, h1, h2, h3, h4, h6⟩⟩ := (e0.and (e1.and (e2.and (e3.and (e4.and e6))))).exists
  have h7 : (M + N.m - N.a) / N.b < M * X e + Z e := by
    have : M * X e + Z e = M * X0 + (1 + q * X0) + (-M - q - κ) * e := by simp only [hZ, hX]; ring
    rw [this, rv]
    linarith [mul_pos (sub_pos.2 κM) h0]
  have h8 : (1 - N.c - N.k) * X e + N.J * Z e < N.J := by
    have : (1 - N.c - N.k) * X e + N.J * Z e = N.J - N.J * (κ * e) := by
      simp only [hZ]; linear_combination X e * eq
    rw [this]
    linarith [mul_pos J0 (mul_pos κ0 h0)]
  have h5 : N.k * X e + (1 - N.J - N.c) * Z e < N.k := by
    have : N.k * X e + (1 - N.J - N.c) * Z e = N.k * X0 + (1 - N.J - N.c) * (1 + q * X0) - (σ - (N.J + N.c - 1) * κ) * e := by
      rw [← σk]; simp only [hZ, hX]; ring
    rw [this]
    have κ1 : (N.J + N.c - 1) * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by linarith [L.J1]) κ0.le
    linarith [mul_pos (show 0 < σ - (N.J + N.c - 1) * κ by linarith) h0]
  refine ⟨by linarith, A1.le, A2.le, A3, G, M, X e, Z e, hG, hM, h1, h2, h3, h4, h7, h5, h8, h6⟩

/-- One shape satisfies all hypotheses of `near_of_class` for a shape. -/
example : ∃ N : Nums, N.Label ∧ N.LowFCorner ∧ N.CornerLeft ∧ ¬ N.SqueezeWindow ∧
    0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) :=
  ⟨⟨232/3, 568/7, 77, 3/164, 24/23, 491/493, 358/397, 22/23, 36/415, 146577249752/146826578775, 3997487791/293653157550, 1942143276/159551160205⟩,
    by constructor <;> norm_num, by norm_num [Nums.LowFCorner], by norm_num [Nums.CornerLeft], by norm_num [Nums.SqueezeWindow], by norm_num⟩

end LowFGap

end MinimalityExtra.PentagonalBipyramid
