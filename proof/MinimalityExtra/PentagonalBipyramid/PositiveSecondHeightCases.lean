module

public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeightViews
public import MinimalityExtra.PairsOfQuadrilateralViews

@[expose] public section

/-!
# The letter of the face `126` positive: two pairs of outlines

`Case` collects the solid and its numbers, with `H > 0` and `N > 0`. `Case.k2rows`, `Case.lstar` and `Case.lemmaB` are the inequalities that the views give.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

noncomputable section

namespace MinimalityExtra.PositiveSecondHeight

open StoppedWall SweepThroughAFace PentagonalBipyramid MinimalityExtra.PairOfOutlines

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N : ℝ}

/-- The solid and what is used of the case. -/
structure Case (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k R H s0 s1 G N : ℝ) : Prop where
  W : Ring x U V a b m i d f J c k
  Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N
  hL : ¬ IsLocallyRupert (univ.image x)
  a0 : 0 < a
  b0 : 0 < b
  m0 : 0 < m
  i0 : 0 < i
  d0 : 0 < d
  f0 : 0 < f
  c0 : 0 < c
  k0 : 0 < k
  iJ : i < J
  J1 : J < 1
  di : d < i * b
  L0 : d * m < b * f
  hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)
  hR : (1 - i) * R = f - d * s1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  del : 0 < c * (a - 1 - m) - b * (J + k - 1)
  s10 : 0 < s1
  km : k ≤ J * m
  bJc : 1 ≤ b * J + c
  mb : b * s1 < m
  R1 : 1 < R
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  hN : N * (i * b - d) = b * (1 - f) + d * (m - a)
  H0 : 0 < H
  H1 : H < 1
  ck : 1 ≤ c + k
  am : m ≤ a
  front : (1 - b) * k + m * (1 - J - c) < 0
  far : 1 - c - k + J * (m - b) < 0
  S0 : 0 ≤ H + m - b * s0
  h0 : 0 < b * s0 - H
  K : b * (1 - i) - d * (a - 1) ≤ 0
  tee : J * (f - d) ≤ (1 - i) * (1 - c - k)

namespace Case

variable (C : Case x U V a b m i d f J c k R H s0 s1 G N)
include C

theorem fd : f ≤ d := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (C.iJ.trans C.J1).le) (show 1 - c - k ≤ 0 by linarith [C.ck])
  have h2 : J * (f - d) ≤ J * 0 := by linarith [C.tee]
  linarith [le_of_mul_le_mul_left h2 (C.i0.trans C.iJ)]

private theorem I0 : (1 - c - k) / J ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [C.ck]) (C.i0.trans C.iJ).le

private theorem X4 : 1 - b + (1 - J - c) / k * m < 0 := by
  have k0 := C.k0
  have e : 1 - b + (1 - J - c) / k * m = ((1 - b) * k + m * (1 - J - c)) / k := by field_simp
  rw [e]; exact div_neg_of_neg_of_pos C.front k0

theorem Y4 : (1 - c - k) / J - b + m < 0 := by
  have J0 := C.i0.trans C.iJ
  have e : (1 - c - k) / J - b + m = (1 - c - k + J * (m - b)) / J := by field_simp; ring
  rw [e]; exact div_neg_of_neg_of_pos C.far J0

theorem D0 : x 5 - x 3 ≠ 0 ∧ 0 < i * b - d := ⟨fun h => by
  have := C.W.pos.2.2.2.2.2.2.2
  rw [h] at this; simp [det3] at this, sub_pos.2 C.di⟩

theorem N0' (h : 0 < b * (1 - f) - d * (a - m)) : 0 < N := by
  have e : 0 < N * (i * b - d) := by rw [C.hN]; linarith
  exact pos_of_mul_pos_left e C.D0.2.le

theorem indep (v : Fin 3 → ℝ) (h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) : ⟪vw x v, vw x v⟫ ≠ 0 :=
  fun e => vw_ne C.Vs v h C.b0 C.m0 (inner_self_eq_zero.1 e)

/-- **F4.** `de < R M`. -/
theorem F4 : 0 < R * (a - m - 1) + b * s1 := by
  have i1 : 0 < 1 - i := by linarith [C.iJ, C.J1]
  have hr : R * (1 - J) = c * s1 + k := by
    have h : (1 - i) * (R * (1 - J) - (c * s1 + k)) = 0 := by linear_combination (1 - J) * C.hR - C.es
    linarith [(mul_eq_zero.1 h).resolve_left i1.ne']
  have h1 : 0 < b * k * (R - 1) := mul_pos (mul_pos C.b0 C.k0) (sub_pos.2 C.R1)
  have h2 := mul_pos C.del (show 0 < R by linarith [C.R1])
  have e : c * (R * (a - m - 1) + b * s1) = (c * (a - 1 - m) - b * (J + k - 1)) * R + b * k * (R - 1) := by
    linear_combination (-b) * hr
  have h3 : 0 < c * (R * (a - m - 1) + b * s1) := by rw [e]; linarith
  exact pos_of_mul_pos_right h3 C.c0.le

theorem u0 : (m * G + 1 - a) / b < 0 := by
  have h : m * G + 1 - a < 0 := by
    have e : (b * f - d * m) * (m * G + 1 - a) = b * (m * (1 - i) - f * (a - 1)) := by linear_combination m * C.hG
    have i1 : 0 < 1 - i := by linarith [C.iJ, C.J1]
    have a1 : 0 < a - 1 := pos_of_mul_pos_right (show 0 < d * (a - 1) by linarith [C.K, mul_pos C.b0 i1]) C.d0.le
    have h1 : m * (1 - i) - f * (a - 1) < 0 := by
      have h2 := mul_le_mul_of_nonneg_left C.K C.m0.le
      have h3 := mul_lt_mul_of_pos_right C.L0 a1
      have h4 : b * (m * (1 - i) - f * (a - 1)) < 0 := by linarith
      exact neg_of_mul_neg_right h4 C.b0.le
    exact neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg C.b0 h1) (sub_pos.2 C.L0).le
  exact div_neg_of_neg_of_pos h C.b0

theorem v6 (t : ℝ) : N * t - (N + m - a) / b * b + m = N * (t - 1) + a := by
  have := C.b0.ne'; field_simp; ring

theorem v1 (t : ℝ) : t - (m * G + 1 - a) / b * b + G * m = t - 1 + a := by
  have := C.b0.ne'; field_simp; ring

end Case
set_option maxHeartbeats 1000000 in
/-- **K2.** Five rows and their sum. -/
theorem Case.k2rows (C : Case x U V a b m i d f J c k R H s0 s1 G N) (Np : 0 < N) (S0p : 0 < H + m - b * s0) (de : 0 < R - b * s1) (th s X Pi N1 Tt : ℝ) (th0 : 0 ≤ th)
    (hT : Tt * k = b * k - m * (1 - J - c))
    (hs : s * (R - b * s1) = th * (J * b * (Tt - 1) + c * Tt) - b) (s0' : 0 ≤ s)
    (x0 : 0 ≤ X)
    (hPi : Pi = th * Tt * J - (a - 1) + s * s1) (hN1 : N1 = m * (a - 2) + th * ((1 - k) * Tt - m * J) + X)
    (low : -(k * Pi) ≤ J * N1) (top : N1 ≤ (a - m) * Pi) :
    0 ≤ -(b * (b - c * th)) * ⟪x 4 - x 3, x 4 - x 3⟫
      + (m * (b - c * th) + b * (m - (1 - k) * th) - b * X) * ⟪x 4 - x 3, x 6 - x 3⟫
      - (m * (m - (1 - k) * th) - X * (b * s0 - H)) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
  have a0 := C.a0
  have b0 := C.b0
  have m0 := C.m0
  have c0 := C.c0
  have d0 := C.d0
  have k0 := C.k0
  have i0 := C.i0
  have f0 := C.f0
  have H0 := C.H0
  have h0 := C.h0
  have s10 := C.s10
  have R1 := C.R1
  have am := C.am
  have J0 : 0 < J := i0.trans C.iJ
  have I0 := C.I0
  have X4 := C.X4
  have Y4 := C.Y4
  have G1 := C.Vs.G1
  have N1' := C.Vs.N1
  have s01 := C.Vs.s01
  have ss := C.Vs.ss
  have T1 : 1 < Tt := by
    have h : 0 < (Tt - 1) * k := by nlinarith [C.front, hT]
    linarith [pos_of_mul_pos_left h k0.le]
  have k1 : k < 1 := by linarith [C.e1, mul_pos J0 H0, mul_pos c0 (show 0 < s0 by linarith)]
  have Pi0 : 0 ≤ Pi := by
    by_contra h
    rw [not_le] at h
    have h1 : -(k * Pi) ≤ J * ((a - m) * Pi) := low.trans (mul_le_mul_of_nonneg_left top J0.le)
    have h2 : (J * (a - m) + k) * Pi < 0 := mul_neg_of_pos_of_neg (by have := mul_nonneg J0.le (sub_nonneg.2 am); linarith) h
    linarith
  have F0 : 0 < |(1 - J - c) / k| + 1 - (1 - J - c) / k := by linarith [le_abs_self ((1 - J - c) / k)]
  have h0m : b * s0 - H < m := by linarith
  have hu1 := C.v1
  have hv1 := C.v6
  have hA : 0 ≤ J * N1 + k * Pi := by linarith
  have hB : 0 ≤ m * Pi + N1 := by
    have h := mul_le_mul_of_nonneg_right C.km Pi0
    exact nonneg_of_mul_nonneg_right (show 0 ≤ J * (m * Pi + N1) by linarith) J0
  have hC : 0 ≤ (a - m) * Pi - N1 := by linarith
  have hD : 0 < c * (a - 1 - m) - b * (J + k - 1) := C.del
  have hE : 0 ≤ (b * J + c) * ((a - m) * Pi - N1) := mul_nonneg (by linarith [C.bJc]) hC
  have hF : 0 ≤ Pi * (b * J + c - 1) := mul_nonneg Pi0 (by linarith [C.bJc])
  have hG' : 0 < (a - 1 + Tt) * (k * b + c * m) := mul_pos (by
    have := pos_of_mul_pos_left (show 0 < a * 1 by linarith) zero_le_one
    linarith) (add_pos (mul_pos k0 b0) (mul_pos c0 m0))
  -- R1
  have E1 : 0 ≤ ⟪vw x ![1, 0, 0], vw x ![Pi, -(Pi * b), -N1]⟫ := by
    refine row C.W C.Vs C.hL ![0, 4, 3, 2, 6] (by decide) ![4, 3, 2, 6, 5] ![9, 8, 7, 7, 9] (by unfold ringFaces; decide)
      ![1, 0, 0] ![0, 0, -1] _ (-1) 0 (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
    · have p1 : 0 < (1 : ℝ) + 0 + (1 - J - c) / k * 0 := by norm_num
      have p2 : -(0 : ℝ) = 0 ∧ 0 < -(-1 : ℝ) := by norm_num
      have p3 : -(m / b) * 0 - 0 = (0 : ℝ) ∧ 0 < -(m / b) * 0 - (-1 : ℝ) := by norm_num
      have p4 : 0 < N * 1 + (N + m - a) / b * 0 + 0 := by linarith
      have p5 : 0 < H * 1 + s0 * 0 + 0 := by linarith
      fin_cases j
      exacts [.inl p1, .inr p2, .inr p3, .inl p4, .inl p5]
    · have n1 : (1 - c - k) / J * 1 + 0 + 0 < 0 ∨ (1 - c - k) / J * 1 + 0 + 0 = 0 ∧ (1 - c - k) / J * 0 + 0 + (-1 : ℝ) < 0 := by
        rcases lt_or_eq_of_le I0 with h | h
        · exact .inl (by linarith)
        · exact .inr ⟨by linarith, by linarith⟩
      have n2 : -(1 : ℝ) < 0 := by norm_num
      have n3 : -(1 : ℝ) - 0 / b < 0 := by simp
      fin_cases j
      exacts [n1, .inl n2, .inl n3, .inl n3, n1]
    · (simp [T, d3, co]; linarith)
    · fin_cases j <;> (simp [T, d3, co]; (first | linarith | (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)])))
  -- R2
  have E2 : 0 ≤ ⟪vw x ![1, -b, m], vw x ![a - 1, b, -m]⟫ := by
    refine row C.W C.Vs C.hL ![0, 5, 2, 6] (by decide) ![0, 1, 6, 5] ![4, 2, 7, 9] (by unfold ringFaces; decide)
      ![1, -b, m] ![1, 0, 1] _ (-1) 0 (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
    · have p1 : 0 < R * 1 + s1 * -b + m := by linarith [C.mb]
      have p2 : 0 < 1 + (m * G + 1 - a) / b * -b + G * m := by
        have := hu1 1
        linarith
      have p3 : 0 < N * 1 + (N + m - a) / b * -b + m := by
        have := hv1 1
        linarith
      have p4 : 0 < H * 1 + s0 * -b + m := by linarith
      fin_cases j
      exacts [.inl p1, .inl p2, .inl p3, .inl p4]
    · have n1 : 1 + -b + (1 - J - c) / k * m < 0 := by linarith
      have n2 : -(m / b) * -b - m = 0 ∧ -(m / b) * 0 - 1 < 0 := ⟨by field_simp; ring, by norm_num⟩
      have n3 : -(1 : ℝ) - -b / b = 0 ∧ -(1 : ℝ) - 0 / b < 0 := ⟨by field_simp; ring, by simp⟩
      have n4 : (1 - c - k) / J * 1 + -b + m < 0 := by linarith
      fin_cases j
      exacts [.inl n1, .inr n2, .inr n3, .inl n4]
    · (simp [T, d3, co]; (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)]))
    · fin_cases j <;> (simp [T, d3, co]; (first | linarith | (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)])))
  -- R3
  have E3 : 0 ≤ ⟪vw x ![Tt, -b, m], vw x ![-J, -c, 1 - k]⟫ := by
    refine row C.W C.Vs C.hL ![0, 5, 2, 6] (by decide) ![0, 1, 6, 5] ![4, 2, 7, 9] (by unfold ringFaces; decide)
      ![Tt, -b, m] ![-(|(1 - J - c) / k| + 1), 0, 1] _ (-1) 0 (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
    · have p1 : 0 < R * Tt + s1 * -b + m := by
        have h1 : s1 * b < s0 * b := mul_lt_mul_of_pos_right ss b0
        have h2 : Tt < R * Tt := by nlinarith [mul_pos (sub_pos.2 R1) (show 0 < Tt by linarith)]
        have h3 : s1 * b < H + m := by linarith
        linarith [C.H1]
      have p2 : 0 < Tt + (m * G + 1 - a) / b * -b + G * m := by
        have := hu1 Tt
        have e : 0 < Tt - 1 + a := by linarith
        linarith
      have p3 : 0 < N * Tt + (N + m - a) / b * -b + m := by
        have := hv1 Tt
        have e : 0 < N * (Tt - 1) + a := by have := mul_pos Np (sub_pos.2 T1); linarith
        linarith
      have p4 : 0 < H * Tt + s0 * -b + m := by
        have := mul_pos H0 (sub_pos.2 T1)
        linarith [C.S0]
      fin_cases j
      exacts [.inl p1, .inl p2, .inl p3, .inl p4]
    · have n1 : Tt + -b + (1 - J - c) / k * m = 0 ∧ -(|(1 - J - c) / k| + 1) + 0 + (1 - J - c) / k * 1 < 0 := by
        refine ⟨?_, by linarith⟩
        field_simp
        linear_combination hT
      have n2 : -(m / b) * -b - m = 0 ∧ -(m / b) * 0 - 1 < 0 := ⟨by field_simp; ring, by norm_num⟩
      have n3 : -Tt - -b / b < 0 := by
        have : -b / b = -1 := by field_simp
        linarith
      have n4 : (1 - c - k) / J * Tt + -b + m < 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg I0 (sub_nonneg.2 T1.le)
        linarith
      fin_cases j
      exacts [.inr n1, .inr n2, .inl n3, .inl n4]
    · (simp [T, d3, co]; (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)]))
    · fin_cases j <;> (simp [T, d3, co]; (first | linarith | (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)])))
  -- R4
  have E4 : 0 ≤ ⟪vw x ![1, -b, b * s0 - H], vw x ![0, 0, 1]⟫ := by
    refine row C.W C.Vs C.hL ![0, 5, 3, 6] (by decide) ![0, 2, 7, 5] ![4, 3, 8, 9] (by unfold ringFaces; decide)
      ![1, -b, b * s0 - H] ![0, -1, s0 + 1] _ (-1) 0 (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
    · have p1 : 0 < R * 1 + s1 * -b + (b * s0 - H) := by linarith
      have p2 : 0 < -(m / b) * -b - (b * s0 - H) := by
        have e : -(m / b) * -b = m := by field_simp
        linarith
      have p3 : -(1 : ℝ) - -b / b = 0 ∧ 0 < -(0 : ℝ) - -1 / b := by
        refine ⟨by field_simp; ring, ?_⟩
        have e : -(0 : ℝ) - -1 / b = 1 / b := by ring
        rw [e]; exact one_div_pos.2 b0
      have p4 : H * 1 + s0 * -b + (b * s0 - H) = 0 ∧ 0 < H * 0 + s0 * -1 + (s0 + 1) := ⟨by ring, by linarith⟩
      fin_cases j
      exacts [.inl p1, .inl p2, .inr p3, .inr p4]
    · have n1 : 1 + -b + (1 - J - c) / k * (b * s0 - H) < 0 := by
        have b1 : 1 < b := by
          have h1 := mul_le_mul_of_nonneg_left C.fd (show (0:ℝ) ≤ 1 by norm_num)
          have h2 : 1 ≤ i * (H + b * (1 - s0)) := by
            have := mul_lt_mul_of_pos_right C.di (sub_pos.2 s01)
            nlinarith [C.e2, C.fd]
          have h3 : 0 < H + b * (1 - s0) := by have := mul_pos b0 (sub_pos.2 s01); linarith
          have h4 := mul_lt_mul_of_pos_right (C.iJ.trans C.J1) h3
          linarith
        rcases le_or_gt 0 ((1 - J - c) / k) with F | F
        · have := mul_le_mul_of_nonneg_left h0m.le F
          linarith
        · have := mul_neg_of_neg_of_pos F h0
          linarith
      have n2 : -(b * s0 - H) < 0 := by linarith
      have n3 : -(1 : ℝ) < 0 := by norm_num
      have n4 : (1 - c - k) / J * 1 + -b + (b * s0 - H) < 0 := by linarith
      fin_cases j
      exacts [.inl n1, .inl n2, .inl n3, .inl n4]
    · (simp [T, d3, co]; (field_simp; ring_nf; nlinarith [mul_nonneg a0.le hE, mul_nonneg a0.le hF, mul_pos a0 hG', hG', mul_pos a0 hD, mul_pos a0 (mul_pos k0 b0), mul_pos a0 (mul_pos c0 m0)]))
    · fin_cases j <;> simp [T, d3, co] <;> linarith
  -- R6
  have E6 : 0 ≤ ⟪vw x ![-s1, R, 0], vw x ![1, 0, 0]⟫ := by
    refine row C.W C.Vs C.hL ![1, 5, 3, 6] (by decide) ![0, 3, 8, 5] ![1, 2, 7, 6] (by unfold ringFaces; decide)
      ![-s1, R, 0] ![1, 0, -R / 2] _ 1 0 (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
    · have p1 : R * -s1 + s1 * R + 0 = 0 ∧ 0 < R * 1 + s1 * 0 + -R / 2 := ⟨by ring, by linarith⟩
      have p2 : -(0 : ℝ) = 0 ∧ 0 < -(-R / 2) := ⟨by ring, by linarith⟩
      have p3 : 0 < -(-s1) := by linarith
      have p4 : 0 < H * -s1 + s0 * R + 0 := by
        have h1 := mul_lt_mul_of_pos_left C.H1 s10
        have h2 := mul_lt_mul_of_pos_left R1 (show 0 < s0 by linarith)
        linarith
      fin_cases j
      exacts [.inr p1, .inr p2, .inl p3, .inl p4]
    · have u0 := C.u0
      have n1 : -s1 + (m * G + 1 - a) / b * R + G * 0 < 0 := by
        have := mul_neg_of_neg_of_pos u0 (show 0 < R by linarith)
        linarith
      have n2 : -(m / b) * R - 0 < 0 := by
        have := mul_pos (div_pos m0 b0) (show 0 < R by linarith)
        linarith
      have n3 : -(-s1) - R / b < 0 := by
        have h : s1 < R / b := (lt_div_iff₀ b0).2 (by linarith)
        linarith
      have n4 : N * -s1 + (N + m - a) / b * R + 0 < 0 := by
        have h1 : N * (R - s1 * b) < (a - m) * R := by
          have h2 := mul_lt_mul_of_pos_right N1' de
          linarith [C.F4]
        have e : N * -s1 + (N + m - a) / b * R + 0 = (N * (R - s1 * b) - (a - m) * R) / b := by field_simp; ring
        rw [e]; exact div_neg_of_neg_of_pos (by linarith) b0
      fin_cases j
      exacts [.inl n1, .inl n2, .inl n3, .inl n4]
    · (simp [T, d3, co]; positivity)
    · fin_cases j <;> simp [T, d3, co] <;> linarith
  have sum := add_nonneg (add_nonneg (add_nonneg (add_nonneg E1 E2) (mul_nonneg th0 E3)) (mul_nonneg x0 E4)) (mul_nonneg s0' E6)
  simp only [vw, view, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at sum
  generalize x 5 - x 3 = p at sum ⊢
  generalize x 4 - x 3 = e at sum ⊢
  generalize x 6 - x 3 = g at sum ⊢
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at sum
  rw [real_inner_comm p e, real_inner_comm p g, real_inner_comm e g] at sum
  have e1' := C.e1
  subst hPi hN1
  refine sum.trans_eq ?_
  linear_combination (⟪p, e⟫) * hs

private theorem T_cont {n : ℕ} (r : Fin (n + 3) → Fin 7) (j : Fin (n + 3)) (σ : ℝ) {g0 g1 g2 : ℝ → ℝ} (h0 : Continuous g0) (h1 : Continuous g1) (h2 : Continuous g2) :
    Continuous fun t => σ * T a b m i d f J c k r j ![g0 t, g1 t, g2 t] := by
  unfold T d3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

theorem ev {g : ℝ → ℝ} (h : Continuous g) (g0 : 0 < g 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t :=
  nhdsWithin_le_nhds (h.continuousAt.eventually (lt_mem_nhds g0))

private theorem vw_neg (v : Fin 3 → ℝ) : vw x ![-v 0, -v 1, -v 2] = -vw x v := by
  unfold vw view
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, neg_add]

set_option maxHeartbeats 2000000 in
/-- **L\*.** `S0 < psi h` and `b + I (M - 1) ≥ 0`, by the pair `APCQ` and `BPEQ` (`M ≥ 1`) or `BPDQ` (`M < 1`). -/
theorem Case.lstar (C : Case x U V a b m i d f J c k R H s0 s1 G N) (de : 0 < R - b * s1)
    (low : (H + m - b * s0) * d < (i * b - d) * (1 - H)) (big : (c + k - 1) * (a - m - 1) ≤ b * J) : False := by
  have a0 := C.a0
  have b0 := C.b0
  have m0 := C.m0
  have H0 := C.H0
  have h0 := C.h0
  have s10 := C.s10
  have R1 := C.R1
  have J0 : 0 < J := C.i0.trans C.iJ
  have I0 := C.I0
  have X4 := C.X4
  have Y4 := C.Y4
  have G1 := C.Vs.G1
  have N1' := C.Vs.N1
  have M0 : 0 < a - m := by
    have h : 0 < R * (a - m) := by have := C.F4; linarith
    exact pos_of_mul_pos_right h (by linarith)
  have EAQ : 0 ≤ (1 - c - k) / J * (a - m - 1) + b := by
    have e : (1 - c - k) / J * (a - m - 1) + b = (b * J - (c + k - 1) * (a - m - 1)) / J := by field_simp; ring
    rw [e]; exact div_nonneg (by linarith) J0.le
  have hv1 := C.v1
  have hv6 := C.v6
  have c0 := C.c0
  have k0 := C.k0
  have d0 := C.d0
  have i0 := C.i0
  have f0 := C.f0
  have i1 : i < 1 := C.iJ.trans C.J1
  have F2 : 0 < 1 + d - i - f := by linarith [C.fd]
  have hQ : 0 < b * (f + i - 1) - d * (1 + m) := by
    have e : b * (f + i - 1) - d * (1 + m) = (i * b - d) * (1 - H) - (H + m - b * s0) * d := by linear_combination b * C.e2
    rw [e]; linarith
  have bm : 1 + m < b := by
    have h1 : b * (f + i - 1) ≤ b * d := mul_le_mul_of_nonneg_left (by linarith) b0.le
    have h2 : d * (1 + m) < d * b := by linarith
    exact lt_of_mul_lt_mul_left h2 d0.le
  have hE : 0 < i * (b - m) - (1 + d - f) := by
    have h : 0 < b * (i * (b - m) - (1 + d - f)) := by
      have e : b * (i * (b - m) - (1 + d - f)) = (b * (f + i - 1) - d * (1 + m)) + (b - 1 - m) * (i * b - d) := by ring
      have := mul_pos (show 0 < b - 1 - m by linarith) (sub_pos.2 C.di)
      rw [e]; linarith
    exact pos_of_mul_pos_right h b0.le
  have hB : 0 < f * (b - 1) - (1 + d - i) * m := by
    have h := mul_nonneg (sub_pos.2 i1).le (show 0 ≤ b - 1 - m by linarith)
    have e : f * (b - 1) - (1 + d - i) * m = (b * (f + i - 1) - d * (1 + m)) + (1 - i) * (b - 1 - m) + (1 + d - i - f) := by ring
    rw [e]; linarith
  have hb1 : 0 < f * (b + (a - m - 1)) := mul_pos f0 (by linarith)
  have hmD : 0 < m * (c * (a - m - 1) - b * (J + k - 1)) := mul_pos m0 (by linarith [C.del])
  have hMD : 0 < (a - m) * (c * (a - m - 1) - b * (J + k - 1)) := mul_pos M0 (by linarith [C.del])
  have hD : 0 < c * (a - m - 1) - b * (J + k - 1) := by linarith [C.del]
  have tPy : 0 < 1 * T a b m i d f J c k ![1, 5, 4, 6] 0 ![a - m - 1, b, 0] := by
    simp [T, d3, co]; linarith
  -- the signs next to `-C'`
  have key : ∀ κ : ℝ, 0 ≤ κ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ ⟪vw x ![1 + t + κ * t * (a - m - 1), -b + κ * t * b, m + t], vw x ![a - m - 1, b, 0]⟫ ∧
      0 ≤ ⟪vw x ![a - m - 1, b, 0], -vw x ![1 + t + κ * t * (a - m - 1), -b + κ * t * b, m + t]⟫ := by
    intro κ κ0
    have p1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < R * (1 + t + κ * t * (a - m - 1)) + s1 * (-b + κ * t * b) + (m + t) :=
      ev (by fun_prop) (by have := C.mb; simp only [mul_zero, zero_mul, add_zero]; linarith)
    have p2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (1 + t + κ * t * (a - m - 1)) + (m * G + 1 - a) / b * (-b + κ * t * b) + G * (m + t) :=
      ev (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; have := hv1 1; linarith)
    have p3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < N * (1 + t + κ * t * (a - m - 1)) + (N + m - a) / b * (-b + κ * t * b) + (m + t) :=
      ev (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; have := hv6 1; linarith)
    have n1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -((1 + t + κ * t * (a - m - 1)) + (-b + κ * t * b) + (1 - J - c) / k * (m + t)) :=
      ev (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; linarith)
    have n4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 + t + κ * t * (a - m - 1)) + (-b + κ * t * b) + (m + t)) :=
      ev (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; linarith)
    have tA : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -1 * T a b m i d f J c k ![0, 5, 2, 6] 0 ![1 + t + κ * t * (a - m - 1), -b + κ * t * b, m + t] :=
      ev (T_cont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by
        simp [T, d3, co]; (field_simp; ring_nf; nlinarith [hQ, hE, hB, hb1, hmD, hMD, hD, bm, C.L0, C.di, mul_pos a0 hD, mul_pos a0 hQ, mul_pos a0 (mul_pos c0 m0), mul_pos a0 (mul_pos k0 b0)]))
    have tP : ∀ j : Fin 4, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 * T a b m i d f J c k ![1, 5, 4, 6] j
        ![-(1 + t + κ * t * (a - m - 1)), -(-b + κ * t * b), -(m + t)] := fun j =>
      ev (T_cont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by fin_cases j <;> simp [T, d3, co] <;> linarith)
    have tD : ∀ j : Fin 4, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 * T a b m i d f J c k ![1, 5, 3, 6] j
        ![-(1 + t + κ * t * (a - m - 1)), -(-b + κ * t * b), -(m + t)] := fun j =>
      ev (T_cont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by fin_cases j <;> simp [T, d3, co] <;> (first | linarith | (field_simp; ring_nf; nlinarith [hQ, hE, hB, hb1, hmD, hMD, hD, bm, C.L0, C.di, mul_pos a0 hD, mul_pos a0 hQ, mul_pos a0 (mul_pos c0 m0), mul_pos a0 (mul_pos k0 b0)])))
    filter_upwards [p1, p2, p3, n1, n4, tA, eventually_all.2 tP, eventually_all.2 tD, self_mem_nhdsWithin] with t p1 p2 p3 n1 n4 tA tP tD (t0 : 0 < t)
    have κt : 0 ≤ κ * t := mul_nonneg κ0 t0.le
    constructor
    · refine row C.W C.Vs C.hL ![0, 5, 2, 6] (by decide) ![0, 1, 6, 5] ![4, 2, 7, 9] (by unfold ringFaces; decide)
        _ ![0, 0, 0] _ (-1) 0 (fun j => ?_) (fun j => ?_) tA (fun j => ?_)
      · have p4 : 0 < H * (1 + t + κ * t * (a - m - 1)) + s0 * (-b + κ * t * b) + (m + t) := by
          have h1 := mul_nonneg κt (show 0 ≤ (b * s0 - H) + H * (a - m) by have := mul_pos H0 M0; linarith)
          have h2 := mul_pos t0 (show 0 < H + 1 by linarith)
          linarith [C.S0]
        fin_cases j
        exacts [.inl p1, .inl p2, .inl p3, .inl p4]
      · have m2 : -(m / b) * (-b + κ * t * b) - (m + t) < 0 := by
          have e : -(m / b) * (-b + κ * t * b) - (m + t) = -(m * (κ * t)) - t := by field_simp; ring
          rw [e]; linarith [mul_nonneg m0.le κt]
        have m3 : -(1 + t + κ * t * (a - m - 1)) - (-b + κ * t * b) / b < 0 := by
          have e : -(1 + t + κ * t * (a - m - 1)) - (-b + κ * t * b) / b = -t - κ * t * (a - m) := by field_simp; ring
          rw [e]; linarith [mul_nonneg κt M0.le]
        have m1 := neg_pos.1 n1
        have m4 := neg_pos.1 n4
        fin_cases j
        exacts [.inl m1, .inl m2, .inl m3, .inl m4]
      · fin_cases j <;> simp [T, d3, co] <;> (first | linarith | (field_simp; ring_nf; nlinarith [hQ, hE, hB, hb1, hmD, hMD, hD, bm, C.L0, C.di, mul_pos a0 hD, mul_pos a0 hQ, mul_pos a0 (mul_pos c0 m0), mul_pos a0 (mul_pos k0 b0)]))
    · have q1 : 0 < R * (a - m - 1) + s1 * b + 0 := by have := C.F4; linarith
      have q4 : 0 < H * (a - m - 1) + s0 * b + 0 := by have := mul_pos H0 M0; linarith
      have r1 : (a - m - 1) + (m * G + 1 - a) / b * b + G * 0 < 0 := by
        have h := mul_neg_of_pos_of_neg m0 (show G - 1 < 0 by linarith)
        have e : (a - m - 1) + (m * G + 1 - a) / b * b + G * 0 = m * (G - 1) := by field_simp; ring
        rw [e]; exact h
      have r4 : N * (a - m - 1) + (N + m - a) / b * b + 0 < 0 := by
        have h := mul_neg_of_neg_of_pos (show N - 1 < 0 by linarith) M0
        have e : N * (a - m - 1) + (N + m - a) / b * b + 0 = (N - 1) * (a - m) := by field_simp; ring
        rw [e]; exact h
      have ne : -vw x ![1 + t + κ * t * (a - m - 1), -b + κ * t * b, m + t]
          = vw x ![-(1 + t + κ * t * (a - m - 1)), -(-b + κ * t * b), -(m + t)] :=
        (vw_neg (x := x) ![1 + t + κ * t * (a - m - 1), -b + κ * t * b, m + t]).symm
      rw [ne]
      rcases le_or_gt 1 (a - m) with M1 | M1
      · refine row C.W C.Vs C.hL ![1, 5, 4, 6] (by decide) ![0, 4, 9, 5] ![1, 3, 8, 6] (by unfold ringFaces; decide)
          _ ![1, 1 - (1 - c - k) / J, 1] _ 1 0 (fun j => ?_) (fun j => ?_) tPy (fun j => (tP j).le)
        · have q2 : 0 < (a - m - 1) + b + (1 - J - c) / k * 0 := by linarith
          have q3 : 0 < (1 - c - k) / J * (a - m - 1) + b + 0 ∨ (1 - c - k) / J * (a - m - 1) + b + 0 = 0 ∧
              0 < (1 - c - k) / J * 1 + (1 - (1 - c - k) / J) + 1 := by
            rcases lt_or_eq_of_le EAQ with h | h
            · exact .inl (by linarith)
            · exact .inr ⟨by linarith, by linarith⟩
          fin_cases j
          exacts [.inl q1, .inl q2, q3, .inl q4]
        · have r2 : -(0 : ℝ) = 0 ∧ -(1 : ℝ) < 0 := by norm_num
          have r3 : -(a - m - 1) < 0 ∨ -(a - m - 1) = 0 ∧ -(1 : ℝ) < 0 := by
            rcases lt_or_eq_of_le M1 with h | h
            · exact .inl (by linarith)
            · exact .inr ⟨by linarith, by norm_num⟩
          fin_cases j
          exacts [.inl r1, .inr r2, r3, .inl r4]
      · refine row C.W C.Vs C.hL ![1, 5, 3, 6] (by decide) ![0, 3, 8, 5] ![1, 2, 7, 6] (by unfold ringFaces; decide)
          _ ![0, 0, -1] _ 1 0 (fun j => ?_) (fun j => ?_) (by simp [T, d3, co]; positivity) (fun j => (tD j).le)
        · have q2 : -(0 : ℝ) = 0 ∧ 0 < -(-1 : ℝ) := by norm_num
          have q3 : 0 < -(a - m - 1) := by linarith
          fin_cases j
          exacts [.inl q1, .inr q2, .inl q3, .inl q4]
        · have r2 : -(m / b) * b - 0 < 0 := by
            have e : -(m / b) * b - 0 = -m := by field_simp; ring
            rw [e]; linarith
          have r3 : -(a - m - 1) - b / b < 0 := by rw [div_self b0.ne']; linarith
          fin_cases j
          exacts [.inl r1, .inl r2, .inl r3, .inl r4]
  obtain ⟨t, ⟨h0', h1'⟩, (t0 : 0 < t)⟩ := (((key 0 le_rfl).and (key 1 zero_le_one)).and self_mem_nhdsWithin).exists
  have zero : ∀ w y : ℝ³, 0 ≤ ⟪w, y⟫ → 0 ≤ ⟪y, -w⟫ → ⟪w, y⟫ = 0 := fun w y h1 h2 => by
    rw [inner_neg_right, real_inner_comm] at h2; linarith
  have z0 := zero _ _ h0'.1 h0'.2
  have z1 := zero _ _ h1'.1 h1'.2
  have e : vw x ![1 + t + 1 * t * (a - m - 1), -b + 1 * t * b, m + t]
      = vw x ![1 + t + 0 * t * (a - m - 1), -b + 0 * t * b, m + t] + t • vw x ![a - m - 1, b, 0] := by
    unfold vw view
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  rw [e, inner_add_left, z0, zero_add, real_inner_smul_left] at z1
  exact C.indep ![a - m - 1, b, 0] (.inr (.inl b0.ne')) ((mul_eq_zero.1 z1).resolve_left t0.ne')

set_option maxHeartbeats 2000000 in
/-- **Lemma B** for this case: `b s1 ≥ R`, by the pair `BPDQ` and `AEDCQ` (`I < 0`) or `CDEQ` (`I = 0`). -/
theorem Case.lemmaB (C : Case x U V a b m i d f J c k R H s0 s1 G N) (Np : 0 < N) (big : R ≤ b * s1) : False := by
  have a0 := C.a0
  have b0 := C.b0
  have m0 := C.m0
  have d0 := C.d0
  have f0 := C.f0
  have H0 := C.H0
  have h0 := C.h0
  have R1 := C.R1
  have J0 : 0 < J := C.i0.trans C.iJ
  have I0 := C.I0
  have G1 := C.Vs.G1
  have N1' := C.Vs.N1
  have am := C.am
  have c0 := C.c0
  have k0 := C.k0
  have i0 := C.i0
  have hfd := C.fd
  have mbf : m / b < f / d := by
    rw [div_lt_div_iff₀ b0 d0]; linarith [C.L0]
  have fd1 : f / d ≤ 1 := (div_le_one d0).2 hfd
  obtain ⟨t1, l1, u1⟩ := exists_between mbf
  obtain ⟨t2, l2, u2⟩ := exists_between u1
  have key : ∀ t : ℝ, m / b < t → t < f / d → ∀ᶠ s in 𝓝[>] (0 : ℝ), ⟪vw x ![1 - s, s, -(s * t)], vw x ![-1, b, 0]⟫ = 0 := by
    intro t lt ut
    have t0 : 0 < t := (div_pos m0 b0).trans lt
    have t11 : t < 1 := ut.trans_le fd1
    have mt : m < b * t := by rw [mul_comm]; exact (div_lt_iff₀ b0).1 lt
    have dt : d * t < f := by rw [mul_comm]; exact (lt_div_iff₀ d0).1 ut
    have tB : ∀ j : Fin 4, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ 1 * T a b m i d f J c k ![1, 5, 3, 6] j ![1 - s, s, -(s * t)] := by
      intro j
      have q1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < d * (1 - s) + d * -(s * t) + (f + i - 1) * s := ev (by fun_prop) (by simpa using d0)
      have q2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < d * (1 - s) + i * s := ev (by fun_prop) (by simpa using d0)
      filter_upwards [q1, q2, self_mem_nhdsWithin] with s q1 q2 (s0' : 0 < s)
      have h := mul_pos s0' (sub_pos.2 dt)
      fin_cases j <;> simp [T, d3, co] <;> linarith
    have p1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (1 - s) + s + (1 - J - c) / k * -(s * t) := ev (by fun_prop) (by simp)
    have p4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < N * (1 - s) + (N + m - a) / b * s + -(s * t) := ev (by fun_prop) (by simpa using Np)
    have p5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < H * (1 - s) + s0 * s + -(s * t) := ev (by fun_prop) (by simpa using H0)
    have n3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 - s := ev (by fun_prop) (by simp)
    have n2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (1 - s) + s / b := ev (by fun_prop) (by simp)
    have nI : (1 - c - k) / J < 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (1 - s) + s + -(s * t)) :=
      fun h => ev (by fun_prop) (by simpa using h)
    have tA : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < -1 * T a b m i d f J c k ![0, 4, 3, 2, 6] 0 ![1 - s, s, -(s * t)] :=
      ev (T_cont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by simp [T, d3, co]; linarith)
    have zA : ∀ j : Fin 5, 0 ≤ -1 * T a b m i d f J c k ![0, 4, 3, 2, 6] j ![1, -b, 0] := by
      intro j; fin_cases j <;> simp [T, d3, co] <;> (first | linarith | positivity | (field_simp; ring_nf; nlinarith [mul_nonneg (show 0 ≤ a - m by linarith) (show 0 ≤ b * J + c by linarith [C.bJc]), C.bJc, am, mul_pos a0 (mul_pos c0 m0), mul_pos a0 (mul_pos k0 b0)]))
    have tC : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 * T a b m i d f J c k ![2, 3, 4, 6] 0 ![1 - s, s, -(s * t)] :=
      ev (T_cont _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (by simp [T, d3, co]; positivity)
    have zC : ∀ j : Fin 4, 0 ≤ 1 * T a b m i d f J c k ![2, 3, 4, 6] j ![1, -b, 0] := by
      intro j; fin_cases j <;> simp [T, d3, co] <;> (first | positivity | (field_simp; ring_nf; nlinarith [mul_nonneg (show 0 ≤ a - m by linarith) (show 0 ≤ b * J + c by linarith [C.bJc]), C.bJc, am, mul_pos a0 (mul_pos c0 m0), mul_pos a0 (mul_pos k0 b0)]))
    filter_upwards [eventually_all.2 tB, p1, p4, p5, n3, n2, tA, tC, self_mem_nhdsWithin,
      (show ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 - c - k) / J < 0 → 0 < -((1 - c - k) / J * (1 - s) + s + -(s * t)) by
        rcases lt_or_eq_of_le I0 with h | h
        · exact (nI h).mono fun _ g _ => g
        · exact Eventually.of_forall fun _ g => absurd h g.ne)] with s tB p1 p4 p5 n3 n2 tA tC (s0' : 0 < s) nI
    have st : 0 < s * t := mul_pos s0' t0
    have u2 : 0 < -(m / b) * s - -(s * t) := by
      have e : -(m / b) * s - -(s * t) = s * (t - m / b) := by ring
      rw [e]; exact mul_pos s0' (sub_pos.2 lt)
    have B : 0 ≤ ⟪vw x ![-1, b, 0], vw x ![1 - s, s, -(s * t)]⟫ := by
      refine row C.W C.Vs C.hL ![1, 5, 3, 6] (by decide) ![0, 3, 8, 5] ![1, 2, 7, 6] (by unfold ringFaces; decide)
        ![-1, b, 0] ![1, 0, -1] _ 1 0 (fun j => ?_) (fun j => ?_) ?_ tB
      · have q1 : 0 < R * -1 + s1 * b + 0 ∨ R * -1 + s1 * b + 0 = 0 ∧ 0 < R * 1 + s1 * 0 + -1 := by
          rcases lt_or_eq_of_le big with h | h
          · exact .inl (by linarith)
          · exact .inr ⟨by linarith, by linarith⟩
        have q2 : -(0 : ℝ) = 0 ∧ 0 < -(-1 : ℝ) := by norm_num
        have q3 : 0 < -(-1 : ℝ) := by norm_num
        have q4 : 0 < H * -1 + s0 * b + 0 := by linarith
        fin_cases j
        exacts [q1, .inr q2, .inl q3, .inl q4]
      · have r1 : -1 + (m * G + 1 - a) / b * b + G * 0 < 0 := by
          have h := mul_neg_of_pos_of_neg m0 (show G - 1 < 0 by linarith)
          have e : -1 + (m * G + 1 - a) / b * b + G * 0 = m * (G - 1) - (a - m) := by field_simp; ring
          have : 0 ≤ a - m := by linarith
          rw [e]; linarith
        have r2 : -(m / b) * b - 0 < 0 := by
          have e : -(m / b) * b - 0 = -m := by field_simp; ring
          rw [e]; linarith
        have r3 : -(-1 : ℝ) - b / b = 0 ∧ -(1 : ℝ) - 0 / b < 0 := by
          rw [div_self b0.ne']; norm_num
        have r4 : N * -1 + (N + m - a) / b * b + 0 < 0 ∨ N * -1 + (N + m - a) / b * b + 0 = 0 ∧ N * 1 + (N + m - a) / b * 0 + -1 < 0 := by
          have e : N * -1 + (N + m - a) / b * b + 0 = m - a := by field_simp; ring
          rcases lt_or_eq_of_le am with h | h
          · exact .inl (by linarith)
          · exact .inr ⟨by linarith, by linarith⟩
        fin_cases j
        exacts [.inl r1, .inl r2, .inr r3, r4]
      · simp [T, d3, co]; positivity
    have A : 0 ≤ ⟪vw x ![1 - s, s, -(s * t)], vw x ![1, -b, 0]⟫ := by
      rcases lt_or_eq_of_le I0 with hI | hI
      · refine row C.W C.Vs C.hL ![0, 4, 3, 2, 6] (by decide) ![4, 3, 2, 6, 5] ![9, 8, 7, 7, 9] (by unfold ringFaces; decide)
          _ ![0, 0, 0] _ (-1) 0 (fun j => ?_) (fun j => ?_) tA zA
        · have q2 : 0 < -(-(s * t)) := by linarith
          fin_cases j
          exacts [.inl p1, .inl q2, .inl u2, .inl p4, .inl p5]
        · have r1 := neg_pos.1 (nI hI)
          have r2 : -(1 - s) < 0 := by linarith
          have r3 : -(1 - s) - s / b < 0 := by linarith
          fin_cases j
          exacts [.inl r1, .inl r2, .inl r3, .inl r3, .inl r1]
      · refine row C.W C.Vs C.hL ![2, 3, 4, 6] (by decide) ![2, 3, 9, 6] ![7, 8, 8, 7] (by unfold ringFaces; decide)
          _ ![0, 0, 0] _ 1 0 (fun j => ?_) (fun j => ?_) tC zC
        · have q2 : 0 < -(-(s * t)) := by linarith
          have q3 : 0 < (1 - c - k) / J * (1 - s) + s + -(s * t) := by
            rw [hI]
            have := mul_pos s0' (sub_pos.2 t11)
            linarith
          fin_cases j
          exacts [.inl u2, .inl q2, .inl q3, .inl p4]
        · have r2 : -(1 - s) < 0 := by linarith
          have r3 : -(1 - s) - s / b < 0 := by linarith
          fin_cases j
          exacts [.inl r3, .inl r2, .inl r2, .inl r3]
    have e : vw x ![1, -b, 0] = -vw x ![-1, b, 0] := by
      unfold vw view
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [e, inner_neg_right] at A
    rw [real_inner_comm] at B
    linarith
  have half : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (eventually_mem_nhdsWithin.mono fun s (h : 0 < s) => half_pos h)
    have h : Tendsto (fun s : ℝ => s / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
    rw [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨⟨z1, z2⟩, z3⟩, (s0' : 0 < s)⟩ :=
    ((((key t1 l1 u1).and (key t2 (l1.trans l2) u2)).and (half.eventually (key t1 l1 u1))).and self_mem_nhdsWithin).exists
  have lin : ∀ s t : ℝ, ⟪vw x ![1 - s, s, -(s * t)], vw x ![-1, b, 0]⟫ = ⟪x 5 - x 3, vw x ![-1, b, 0]⟫
      + s * (⟪x 4 - x 3, vw x ![-1, b, 0]⟫ - ⟪x 5 - x 3, vw x ![-1, b, 0]⟫) - s * t * ⟪x 6 - x 3, vw x ![-1, b, 0]⟫ := by
    intro s t
    generalize vw x ![-1, b, 0] = v
    unfold vw view
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, real_inner_smul_left]
    ring
  have vv : ⟪vw x ![-1, b, 0], vw x ![-1, b, 0]⟫ = -⟪x 5 - x 3, vw x ![-1, b, 0]⟫ + b * ⟪x 4 - x 3, vw x ![-1, b, 0]⟫ := by
    generalize e : vw x ![-1, b, 0] = v
    conv_lhs => arg 2; rw [← e]
    unfold vw view
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, real_inner_smul_left]
    ring
  rw [lin] at z1 z2 z3
  have t12 : t1 - t2 ≠ 0 := (sub_neg.2 l2).ne
  have gv : ⟪x 6 - x 3, vw x ![-1, b, 0]⟫ = 0 := by
    have h : s * (t1 - t2) * ⟪x 6 - x 3, vw x ![-1, b, 0]⟫ = 0 := by linear_combination z2 - z1
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero s0'.ne' t12)
  rw [gv] at z1 z3
  have pv : ⟪x 5 - x 3, vw x ![-1, b, 0]⟫ = 0 := by linear_combination 2 * z3 - z1
  have ev' : ⟪x 4 - x 3, vw x ![-1, b, 0]⟫ = 0 := by
    have h : s * ⟪x 4 - x 3, vw x ![-1, b, 0]⟫ = 0 := by linear_combination z1 + (s - 1) * pv
    exact (mul_eq_zero.1 h).resolve_left s0'.ne'
  rw [pv, ev', neg_zero, mul_zero, add_zero] at vv
  exact C.indep ![-1, b, 0] (.inr (.inl b0.ne')) vv

end MinimalityExtra.PositiveSecondHeight
