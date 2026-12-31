module

public import Mathlib

/-!
# The numbers when both apexes are behind a face

Inequalities between the letters of a bipyramid over a pentagon with `N ≤ 0` and `I ≤ 0`, where `N (i b - d) = b (1 - f) + d (m - a)` is the letter
of the face `126`. They are used in `NonpositiveSecondHeight`.
-/

@[expose] public section

namespace MinimalityExtra.SecondHeight

/-- The numbers, the defining equations of the face letters, and the hypotheses of the case. -/
structure Hy (a b m i d f J c k H s0 s1 R G N u v F I : ℝ) : Prop where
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
  s10 : 0 < s1
  s01 : s1 < s0
  mb : b * s1 < m
  R1 : 1 - J < c * s1 + k
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  hR : R * (1 - J) = c * s1 + k
  hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)
  hu : u * b = m * G + 1 - a
  hF : F * k = 1 - J - c
  hN : N * (i * b - d) = b * (1 - f) + d * (m - a)
  hv : v * b = N + m - a
  hI : I * J = 1 - c - k
  R2 : 1 < R
  H0 : 0 < H
  H1 : H < 1
  s0' : s0 < 1
  F1 : F < 1
  S0 : 0 < H + m - b * s0
  del : 0 < c * (a - 1 - m) - b * (J + k - 1)
  K : b * (1 - i) - d * (a - 1) ≤ 0
  am : m ≤ a
  mle : m ≤ b
  front : (1 - b) * k + m * (1 - J - c) < 0
  far : 1 - c - k + J * (m - b) < 0
  ck : 1 ≤ c + k
  km : k < J * m
  T : J * (f - d) ≤ (1 - i) * (1 - c - k)
  SS : 1 < (b * J + c) * s0
  Nn : b * (1 - f) + d * (m - a) ≤ 0
  B1 : i - d + F * f < 1

namespace Hy

variable {a b m i d f J c k H s0 s1 R G N u v F I : ℝ}

def X (a b m d f c k : ℝ) : ℝ := c * (a * f - m) + k * (a * d - b) + (b * f - d * m)
def th (a m i f J k : ℝ) : ℝ := (J - i) * (a * f - m) + (f - k) * (i * a - 1)
def zz (a b i d J c : ℝ) : ℝ := b * (J - i) + c + d - a * (J * d + i * c)
/-- `ABC(w) = a det (B - A, C - B, w)`. -/
def ABC (a b m i d f J c k x y z : ℝ) : ℝ := X a b m d f c k * x - th a m i f J k * y + zz a b i d J c * z
/-- `EAB(w) = det (A - E, B - A, w)`. -/
def EAB (i d f J c k x y z : ℝ) : ℝ := ((c - 1) * f + k * (1 + d)) * x - (J * f - i * k) * y - (J - i + (J * d + i * c)) * z

variable (C : Hy a b m i d f J c k H s0 s1 R G N u v F I)
include C

theorem J0 : 0 < J := C.i0.trans C.iJ
theorem i1 : i < 1 := C.iJ.trans C.J1
theorem s00 : 0 < s0 := C.s10.trans C.s01
theorem k1 : k < 1 := by linarith [C.e1, mul_pos C.J0 C.H0, mul_pos C.c0 C.s00]
theorem e0 : 0 < i * b - d := sub_pos.2 C.di
theorem w0 : 0 < b * f - d * m := sub_pos.2 C.L0
theorem G0 : G ≤ 0 := by
  have h : G * (b * f - d * m) ≤ 0 := by rw [C.hG]; exact C.K
  by_contra hc
  exact absurd h (not_le.2 (mul_pos (not_le.1 hc) C.w0))
theorem N0 : N ≤ 0 := by
  have h : N * (i * b - d) ≤ 0 := by rw [C.hN]; exact C.Nn
  by_contra hc
  exact absurd h (not_le.2 (mul_pos (not_le.1 hc) C.e0))
theorem I0 : I ≤ 0 := by
  have h : I * J ≤ 0 := by rw [C.hI]; linarith [C.ck]
  by_contra hc
  exact absurd h (not_le.2 (mul_pos (not_le.1 hc) C.J0))
theorem a1 : 1 < a := by
  have h : 0 < d * (a - 1) := by linarith [C.K, mul_pos C.b0 (sub_pos.2 C.i1)]
  linarith [pos_of_mul_pos_right h C.d0.le]
theorem u0 : u < 0 := by
  have h : m * G + 1 - a < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos C.m0.le C.G0, C.a1]
  by_contra hc
  exact absurd (C.hu ▸ h) (not_lt.2 (mul_nonneg (not_lt.1 hc) C.b0.le))

/-- **F1.** -/
theorem fd : f ≤ d := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 C.i1.le) (show 1 - c - k ≤ 0 by linarith [C.ck])
  have h2 : J * (f - d) ≤ J * 0 := by linarith [C.T]
  linarith [le_of_mul_le_mul_left h2 C.J0]

/-- **F3.** -/
private theorem F3 : 0 < (1 - J) * f - (1 - i) * k := by
  rw [← C.es]
  have h1 := sub_pos.2 C.i1
  have h2 := sub_pos.2 C.J1
  have := C.c0
  have := C.d0
  exact mul_pos C.s10 (by positivity)
theorem fk : k < f := by
  have h : (1 - J) * k < (1 - i) * k := mul_lt_mul_of_pos_right (by linarith [C.iJ]) C.k0
  have h2 : (1 - J) * k < (1 - J) * f := by linarith [C.F3]
  exact lt_of_mul_lt_mul_left h2 (sub_pos.2 C.J1).le
theorem Jfik : 0 < J * f - i * k := by
  have h := mul_lt_mul_of_pos_left C.fk C.i0
  have h2 := mul_lt_mul_of_pos_right C.iJ C.f0
  linarith

/-- **F4.** -/
theorem F4 : 0 < c * (f - (1 - i)) - d * ((1 - k) - J) := by
  have h1 := sub_pos.2 C.i1
  have h2 := sub_pos.2 C.J1
  have := C.d0
  have := C.c0
  have P : 0 < c * (1 - i) + d * (1 - J) := by positivity
  have h3 : (1 - J - k) * (c * (1 - i) + d * (1 - J)) < c * s1 * (c * (1 - i) + d * (1 - J)) :=
    mul_lt_mul_of_pos_right (by linarith [C.R1]) P
  have e : c * s1 * (c * (1 - i) + d * (1 - J)) = c * ((1 - J) * f - (1 - i) * k) := by rw [← C.es]; ring
  have h4 : 0 < (1 - J) * (c * (f - (1 - i)) - d * ((1 - k) - J)) := by linear_combination h3 + e
  exact pos_of_mul_pos_right h4 h2.le

private theorem F9 : c * (1 - i) < J * d := by
  have F4 := C.F4
  by_contra hc
  have h2 : J * d ≤ c * (1 - i) := not_lt.1 hc
  have h1 := sub_pos.2 C.i1
  have c0 := C.c0
  have J0 := C.J0
  have d0 := C.d0
  have dr : d * (1 - k) < c * f := by linarith
  have fd := C.fd
  rcases C.ck.lt_or_eq with h | h
  · have h3 : (1 - i) * (c + k - 1) ≤ J * (d - f) := by linarith [C.T]
    have h4 : c * (d - f) < d * (c - (1 - k)) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h3 c0.le
    have h6 := mul_lt_mul_of_pos_left h4 J0
    have h7 : c * (1 - i) * (c + k - 1) < J * d * (c + k - 1) := by linarith
    have h8 : c * (1 - i) < J * d := lt_of_mul_lt_mul_right h7 (by linarith)
    linarith
  · have e : d * (1 - k) = c * d := by rw [show 1 - k = c by linarith]; ring
    have := mul_le_mul_of_nonneg_left fd c0.le
    linarith

/-- **F10.** -/
theorem afm : m ≤ a * f := by
  by_contra hc
  have hc := not_le.1 hc
  have a0 := C.a0
  have d0 := C.d0
  have b0 := C.b0
  have f1 : f < 1 := by
    have h : a * f < a * 1 := by linarith [C.am]
    exact lt_of_mul_lt_mul_left h a0.le
  have h1 : b * (1 - f) ≤ d * (a - m) := by linarith [C.Nn]
  rcases C.am.lt_or_eq with q | q
  · have h2 : d * a < b := by
      have h3 : d * (a * f) < d * m := mul_lt_mul_of_pos_left hc d0
      have h4 : (d * a) * f < b * f := by linarith [C.L0]
      exact lt_of_mul_lt_mul_right h4 C.f0.le
    have h5 : b * (a - m) < b * (a * (1 - f)) := mul_lt_mul_of_pos_left (by linarith) b0
    have h6 := mul_le_mul_of_nonneg_left h1 a0.le
    have h7 : d * a * (a - m) < b * (a - m) := mul_lt_mul_of_pos_right h2 (sub_pos.2 q)
    linarith
  · have h2 : 0 < b * (1 - f) := mul_pos b0 (sub_pos.2 f1)
    rw [q, sub_self, mul_zero] at h1
    linarith

private theorem xpos : 0 < X a b m d f c k := by
  unfold X
  have h1 := mul_nonneg C.c0.le (sub_nonneg.2 C.afm)
  have w := C.w0
  rcases lt_or_ge (a * d) b with h | h
  · have h2 : b - a * d ≤ b * f - d * m := by linarith [C.Nn]
    have h3 : 0 < (b - a * d) * (1 - k) := mul_pos (sub_pos.2 h) (sub_pos.2 C.k1)
    linarith
  · linarith [mul_nonneg C.k0.le (sub_nonneg.2 h)]

/-- **F12.** -/
private theorem thpos : 0 < th a m i f J k := by
  have ia : 1 < i * a := by
    have h1 : d * (a - 1) < i * b * (a - 1) := mul_lt_mul_of_pos_right C.di (sub_pos.2 C.a1)
    have h2 : b * (1 - i) < b * (i * (a - 1)) := by linarith [C.K]
    linarith [lt_of_mul_lt_mul_left h2 C.b0.le]
  have h3 := mul_nonneg (sub_nonneg.2 C.iJ.le) (sub_nonneg.2 C.afm)
  have h4 := mul_pos (sub_pos.2 C.fk) (sub_pos.2 ia)
  unfold th; linarith

/-- **F13.** -/
private theorem zneg : zz a b i d J c < 0 := by
  have ia : 1 < i * a := by
    have h1 : d * (a - 1) < i * b * (a - 1) := mul_lt_mul_of_pos_right C.di (sub_pos.2 C.a1)
    have h2 : b * (1 - i) < b * (i * (a - 1)) := by linarith [C.K]
    linarith [lt_of_mul_lt_mul_left h2 C.b0.le]
  have h1 := mul_le_mul_of_nonneg_left (show b * (1 - i) ≤ d * (a - 1) by linarith [C.K]) C.J0.le
  have h2 := mul_pos C.c0 (sub_pos.2 ia)
  have h3 := mul_pos (sub_pos.2 C.J1) C.e0
  unfold zz; linarith

/-- **F14.** -/
theorem PB : 0 < X a b m d f c k * (1 - i) - th a m i f J k * d + zz a b i d J c * (-f) := by
  have PR : R * (c * (1 - i) + d * (1 - J)) = c * f + k * d := by
    have h : (1 - J) * (R * (c * (1 - i) + d * (1 - J)) - (c * f + k * d)) = 0 := by
      linear_combination (c * (1 - i) + d * (1 - J)) * C.hR + c * C.es
    linarith [(mul_eq_zero.1 h).resolve_left (sub_pos.2 C.J1).ne']
  have e : X a b m d f c k * (1 - i) - th a m i f J k * d + zz a b i d J c * (-f)
      = (c * (1 - i) + d * (1 - J)) * ((a - 1) * R + b * s1 - m) := by
    unfold X th zz
    linear_combination (-b) * C.es - (a - 1) * PR
  rw [e]
  have h1 := sub_pos.2 C.i1
  have h2 := sub_pos.2 C.J1
  have := C.d0
  have := C.c0
  have P : 0 < c * (1 - i) + d * (1 - J) := by positivity
  refine mul_pos P ?_
  have F4' : 0 < R * (a - m - 1) + b * s1 := by
    have hr : R * (1 - J) = c * s1 + k := C.hR
    have h1 : 0 < b * k * (R - 1) := mul_pos (mul_pos C.b0 C.k0) (sub_pos.2 C.R2)
    have h2 := mul_pos C.del (show 0 < R by linarith [C.R2])
    have e : c * (R * (a - m - 1) + b * s1) = (c * (a - 1 - m) - b * (J + k - 1)) * R + b * k * (R - 1) := by
      linear_combination (-b) * hr
    have h3 : 0 < c * (R * (a - m - 1) + b * s1) := by rw [e]; linarith
    exact pos_of_mul_pos_right h3 C.c0.le
  have := mul_pos C.m0 (sub_pos.2 C.R2)
  linarith

private theorem EPB : 0 < k * (1 + d - i) + f * (J + c - 1) := by
  have h := mul_lt_mul_of_pos_left C.B1 C.k0
  have e : k * (i - d + F * f) = k * (i - d) + (1 - J - c) * f := by linear_combination f * C.hF
  rw [e] at h; linarith

/-- **F8.** -/
theorem F8 : d * (-u) = 1 - i + (-G) * f := by
  have h : b * (d * (-u) - (1 - i + (-G) * f)) = 0 := by linear_combination (-d) * C.hu + C.hG
  linarith [(mul_eq_zero.1 h).resolve_left C.b0.ne']

/-- `al = b - m (1 - c) / k > 0`, as `al * k`. -/
theorem al : 0 < k * (b - m * F) - m * J := by
  have e : k * (b - m * F) - m * J = k * b - m * (1 - c) := by linear_combination (-m) * C.hF
  rw [e]
  have h1 : m * (1 - c) ≤ m * k := mul_le_mul_of_nonneg_left (by linarith [C.ck]) C.m0.le
  have h2 : m * k ≤ b * k := mul_le_mul_of_nonneg_right C.mle C.k0.le
  by_contra hc
  have hc := not_lt.1 hc
  have h3 : m * k = b * k := le_antisymm h2 (by linarith)
  have mb : m = b := mul_right_cancel₀ C.k0.ne' h3
  have h4 : m * (1 - c) = m * k := by linarith
  have h5 := mul_left_cancel₀ C.m0.ne' h4
  have := C.far
  rw [mb, sub_self, mul_zero] at this
  linarith

theorem T1 : 1 < b - m * F := by
  have h : 0 < k * (b - m * F - 1) := by
    have e : k * (b - m * F - 1) = -((1 - b) * k + m * (1 - J - c)) := by linear_combination (-m) * C.hF
    rw [e]; linarith [C.front]
  linarith [pos_of_mul_pos_right h C.k0.le]

/-- Strict form of `I ≤ 0` and `m ≤ b`. -/
theorem Ib : I - b + m < 0 := by
  have h : (I - b + m) * J < 0 := by
    have e : (I - b + m) * J = 1 - c - k + J * (m - b) := by linear_combination C.hI
    rw [e]; exact C.far
  by_contra hc
  exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 hc) C.J0.le))

/-- `e V ≥ 0`. -/
theorem eV : 0 ≤ i * (a - m) + f - 1 := by
  have h : v * b ≤ 0 := by rw [C.hv]; linarith [C.N0, C.am]
  have h2 : v * b * (i * b - d) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h C.e0.le
  have e : v * b * (i * b - d) = b * (1 - f - i * (a - m)) := by
    rw [C.hv]; linear_combination C.hN
  rw [e] at h2
  by_contra hc
  exact absurd h2 (not_le.2 (mul_pos C.b0 (by linarith)))

/-- The first factor of `EQB`. -/
private theorem EQ0 : 0 ≤ b * (1 - f) + d * m := by
  rcases le_or_gt f 1 with h | h
  · linarith [mul_nonneg C.b0.le (sub_nonneg.2 h), mul_pos C.d0 C.m0]
  have e : b * (1 - f) + d * m = d * (m - b * s0) + b * i * H := by linear_combination (-b) * C.e2
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (show -H ≤ m - b * s0 by linarith [C.S0]) C.d0.le
  have h2 := mul_le_mul_of_nonneg_right C.di.le C.H0.le
  linarith

/-- **C'**, the turn `EQB`. -/
theorem EQB (h : a ≤ (-N) * (b - m * F - 1)) : 0 ≤ (1 + d - f) * (1 + a / (-N)) - i * (b - m) := by
  have n0 : 0 < -N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sub_nonneg.2 C.T1.le)
    linarith [C.a0]
  have G0 := C.EQ0
  have v1 : 1 - f - i * (a - m) < i * b - d := by
    have : 1 - f - i * (a - m) ≤ 0 := by linarith [C.eV]
    linarith [C.e0]
  have key : ((1 + d - f) * (1 + a / (-N)) - i * (b - m)) * ((-N) * (i * b - d))
      = (b * (1 - f) + d * m) * (a * i - (1 + d - f) + i * (b - m)) := by
    have e : (1 + a / (-N)) * (-N) = a - N := by
      have h0 : N ≠ 0 := by intro e; rw [e] at n0; simp at n0
      field_simp; ring
    have e' : ((1 + d - f) * (1 + a / (-N)) - i * (b - m)) * ((-N) * (i * b - d))
        = ((1 + d - f) * (a - N) - i * (b - m) * (-N)) * (i * b - d) := by rw [← e]; ring
    rw [e']
    linear_combination (i * (m - b) + (1 + d - f)) * (-1) * C.hN
  have r : 0 ≤ (b * (1 - f) + d * m) * (a * i - (1 + d - f) + i * (b - m)) := mul_nonneg G0 (by linarith)
  rw [← key] at r
  by_contra hc
  exact absurd r (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hc) (mul_pos n0 C.e0)))

/-- **C1.** -/
theorem C1 (h : 0 ≤ J + u * c + G * (k - 1)) : 0 < b * (1 - k) - c * m := by
  have e : c * (a - 1 - m) - b * (J + k - 1) = (1 + -G) * (b * (1 - k) - c * m) - b * (J + u * c + G * (k - 1)) := by
    linear_combination c * C.hu
  have h1 := mul_nonneg C.b0.le h
  have h2 : 0 < (1 + -G) * (b * (1 - k) - c * m) := by linarith [C.del]
  exact pos_of_mul_pos_right h2 (by linarith [C.G0])

/-- **C2.** -/
theorem C2 (h : ABC a b m i d f J c k (b - m * F) (-b) m ≤ 0) :
    0 < (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a := by
  have a0 := C.a0
  have e : a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)
      = -(ABC a b m i d f J c k (b - m * F) (-b) m) + (b - m * F - 1) * X a b m d f c k - (b - m + -I) * zz a b i d J c := by
    have e0 : a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)
        = a * (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) := by field_simp
    have hh2 : I * J = 1 - c - k := C.hI
    rw [e0]; unfold ABC X th zz
    grobner
  have h1 := mul_pos (sub_pos.2 C.T1) C.xpos
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - m + -I by linarith [C.mle, C.I0]) C.zneg.le
  have h3 : 0 < a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a) := by
    rw [e]; linarith
  exact pos_of_mul_pos_right h3 a0.le

/-- **C3.** -/
theorem C3 (h : J + u * c + G * (k - 1) ≤ 0) :
    0 < (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a := by
  have a0 := C.a0
  have d0 := C.d0
  have c0 := C.c0
  have J0 := C.J0
  have b0 := C.b0
  obtain ⟨g, hg⟩ : ∃ g, g = -G := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; linarith [C.G0]
  have BA : d * (J + u * c + G * (k - 1)) = J * d - c * (1 - i) - g * (c * f - (1 - k) * d) := by
    have h8 := C.F8
    rw [hg]; linear_combination (-c) * h8
  have BA0 : J * d - c * (1 - i) ≤ g * (c * f - (1 - k) * d) := by
    have := mul_nonpos_of_nonneg_of_nonpos d0.le h
    linarith
  have F9 := C.F9
  have cfrd : 0 < c * f - (1 - k) * d := by
    have F9 := C.F9
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos g0 (not_lt.1 hc)
    linarith
  have D0 : 0 ≤ d - f := sub_nonneg.2 C.fd
  have tau : 0 ≤ d - f - (1 - i) * (-I) := by
    have h1 : J * ((1 - i) * (-I)) = (1 - i) * (c + k - 1) := by linear_combination (-(1 - i)) * C.hI
    have h2 : J * ((1 - i) * (-I)) ≤ J * (d - f) := by rw [h1]; linarith [C.T]
    linarith [le_of_mul_le_mul_left h2 J0]
  have q0 : 0 ≤ -I := by linarith [C.I0]
  have Dq : 0 ≤ d - f + i * (-I) := add_nonneg D0 (mul_nonneg C.i0.le q0)
  have gD : 1 ≤ g * (d - f + i * (-I)) := by
    have id : (d - f + i * (-I)) * (J * d - c * (1 - i)) - (c * f - (1 - k) * d)
        = (J * d + i * c) * (d - f - (1 - i) * (-I)) := by
      linear_combination (-d) * C.hI
    have h1 := mul_le_mul_of_nonneg_left BA0 Dq
    have h2 : 0 ≤ (J * d + i * c) * (d - f - (1 - i) * (-I)) :=
      mul_nonneg (add_nonneg (mul_nonneg J0.le d0.le) (mul_nonneg C.i0.le c0.le)) tau
    have h3 : 1 * (c * f - (1 - k) * d) ≤ g * (d - f + i * (-I)) * (c * f - (1 - k) * d) := by linarith
    exact le_of_mul_le_mul_right h3 cfrd
  obtain ⟨S, hS⟩ : ∃ S, S = b * J + c := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact add_nonneg (mul_nonneg b0.le J0.le) c0.le
  have first : 0 < b - (i * b - d) - S * (d - f - (1 - i) * (-I)) + b * (d - f) + (-I) * d := by
    have h1 : 0 < b - (i * b - d) := by linarith [mul_pos b0 (sub_pos.2 C.i1)]
    have h2 : b * J * (d - f - (1 - i) * (-I)) ≤ b * (d - f) := by
      have h3 : b * J * (d - f - (1 - i) * (-I)) ≤ b * 1 * (d - f) :=
        mul_le_mul (mul_le_mul_of_nonneg_left C.J1.le b0.le)
          (by linarith [mul_nonneg (sub_nonneg.2 C.i1.le) q0]) tau (mul_nonneg b0.le zero_le_one)
      linarith
    have h4 : c * (d - f - (1 - i) * (-I)) ≤ (-I) * d := by
      have h5 : c * (d - f - (1 - i) * (-I)) ≤ c * (d - f) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (sub_nonneg.2 C.i1.le) q0]) c0.le
      have h6 : c * f - (1 - k) * d = J * d * (-I) - c * (d - f) := by linear_combination d * C.hI
      have h7 : J * d * (-I) ≤ 1 * d * (-I) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C.J1.le d0.le) q0
      linarith
    rw [hS]; linarith
  have second : 0 < (1 + g) * (i * b - d) - S + g * (d - f + i * (-I)) * S := by
    have h1 := mul_le_mul_of_nonneg_right gD S0
    have h2 : 0 < (1 + g) * (i * b - d) := mul_pos (by linarith) C.e0
    linarith
  have gw : g * (b * f - d * m) = d * (a - 1) - b * (1 - i) := by rw [hg]; linear_combination (-1) * C.hG
  have id : d * a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)
      = (i * b - d) * (b - (i * b - d) - S * (d - f - (1 - i) * (-I)) + b * (d - f) + (-I) * d)
        + (b * f - d * m) * ((1 + g) * (i * b - d) - S + g * (d - f + i * (-I)) * S) := by
    have e : d * a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)
        = d * (a * (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I)) := by
      field_simp
    have hh2 : I * J = 1 - c - k := C.hI
    have L : a * (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I)
        = -(X a b m d f c k + th a m i f J k * b + zz a b i d J c * (b - I)) := by
      unfold X th zz
      linear_combination (a * (d - i * b)) * hh2
    rw [e, L, hS]; unfold X th zz
    linear_combination (-(i * b - d + (d - f - i * I) * (b * J + c))) * gw + (d * a * (i * b - d)) * hh2
  have p : 0 < d * a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a) := by
    rw [id]
    exact add_pos (mul_pos C.e0 first) (mul_pos C.w0 second)
  exact pos_of_mul_pos_right p (mul_nonneg d0.le a0.le)

/-- **C4.** -/
theorem C4 (h : J + u * c + G * (k - 1) ≤ 0) : 0 < ((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k) := by
  have d0 := C.d0
  have c0 := C.c0
  obtain ⟨g, hg⟩ : ∃ g, g = -G := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; linarith [C.G0]
  have h8 : d * (-u) = 1 - i + g * f := by rw [hg]; exact C.F8
  have BA : d * (J + u * c + G * (k - 1)) = J * d - c * (1 - i) - g * (c * f - (1 - k) * d) := by
    rw [hg]; linear_combination (-c) * C.F8
  have BA0 : J * d - c * (1 - i) ≤ g * (c * f - (1 - k) * d) := by
    have := mul_nonpos_of_nonneg_of_nonpos d0.le h
    linarith
  have cfrd : 0 < c * f - (1 - k) * d := by
    have F9 := C.F9
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos g0 (not_lt.1 hc)
    linarith
  have D0 : 0 ≤ d - f := sub_nonneg.2 C.fd
  have s0 : 0 < 1 - i := sub_pos.2 C.i1
  have tau : 0 ≤ d - f - (1 - i) * (-I) := by
    have h1 : J * ((1 - i) * (-I)) = (1 - i) * (c + k - 1) := by linear_combination (-(1 - i)) * C.hI
    have h2 : J * ((1 - i) * (-I)) ≤ J * (d - f) := by rw [h1]; linarith [C.T]
    linarith [le_of_mul_le_mul_left h2 C.J0]
  have key : (1 - i) * (c * f - (1 - k) * d) ≤ (d - f) * (J * f - (1 - k) * (1 - i)) := by
    have e : (d - f) * (J * f - (1 - k) * (1 - i)) - (1 - i) * (c * f - (1 - k) * d) = f * J * (d - f - (1 - i) * (-I)) := by
      linear_combination (-(f * (1 - i))) * C.hI
    have := mul_nonneg (mul_nonneg C.f0.le C.J0.le) tau
    linarith
  have Jf : 0 < J * f - (1 - k) * (1 - i) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos D0 (not_lt.1 hc)
    linarith [mul_pos s0 cfrd]
  have U : J * f - (1 - k) * (1 - i) ≤ (-u) * (c * f - (1 - k) * d) := by
    have h1 := mul_le_mul_of_nonneg_right BA0 C.f0.le
    have h2 : d * (J * f - (1 - k) * (1 - i)) ≤ d * ((-u) * (c * f - (1 - k) * d)) := by
      have e : d * ((-u) * (c * f - (1 - k) * d)) = (1 - i + g * f) * (c * f - (1 - k) * d) := by rw [← h8]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left h2 d0
  have P1 : 0 < (c - 1) * f + k * (1 + d) := by
    have e : (c - 1) * f + k * (1 + d) = (c * f - (1 - k) * d) + (d - f) + k + k * d - k * d := by ring
    rw [e]; linarith [C.k0]
  have final : 0 < (((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k)) * (c * f - (1 - k) * d) := by
    have h1 := mul_le_mul_of_nonneg_left U P1.le
    have id : ((c - 1) * f + k * (1 + d)) * (J * f - (1 - k) * (1 - i)) - (J * f - i * k) * (c * f - (1 - k) * d)
        = (d - f + k) * (J * f - (1 - k) * (1 - i)) - (1 - i - k) * (c * f - (1 - k) * d) := by ring
    have p : 0 < (d - f + k) * (J * f - (1 - k) * (1 - i)) - (1 - i - k) * (c * f - (1 - k) * d) := by
      have p1 := mul_pos C.k0 Jf
      rcases le_or_gt (1 - i - k) 0 with q | q
      · have := mul_nonpos_of_nonpos_of_nonneg q cfrd.le
        linarith [mul_nonneg D0 Jf.le]
      · have p2 : (1 - i - k) * (c * f - (1 - k) * d) < (1 - i) * (c * f - (1 - k) * d) :=
          mul_lt_mul_of_pos_right (by linarith [C.k0]) cfrd
        linarith
    linarith
  exact pos_of_mul_pos_left final cfrd.le

/-- **C5.** -/
theorem C5 (h : ABC a b m i d f J c k (b - m * F) (-b) m ≤ 0) : 0 < ((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k) := by
  have k0 := C.k0
  have al := C.al
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ABC a b m i d f J c k (b - m * F) (-b) m * k
      - (k * (b - m * F) - m * J) * (X a b m d f c k + th a m i f J k) := ⟨_, rfl⟩
  have Q0 : Q < 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg h k0.le
    have h2 := mul_pos al (add_pos C.xpos C.thpos)
    rw [hQ]; linarith
  have id : f * Q = m * ((a * f - m) * (k * (1 + d - i) + f * (J + c - 1))
      - (b * f - d * m) * (((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k))) := by
    have wU : (b * f - d * m) * (-u) = f * (a - 1) - (1 - i) * m := by
      have h : d * ((b * f - d * m) * (-u) - (f * (a - 1) - (1 - i) * m)) = 0 := by
        linear_combination (b * f - d * m) * C.F8 - f * C.hG
      linarith [(mul_eq_zero.1 h).resolve_left C.d0.ne']
    have eQ : Q = m * ((1 - c) * th a m i f J k + k * zz a b i d J c + J * X a b m d f c k) := by
      have hh : F * k = 1 - J - c := C.hF
      rw [hQ]; unfold ABC
      linear_combination (m * th a m i f J k) * hh
    have e : (b * f - d * m) * (((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k))
        = ((c - 1) * f + k * (1 + d)) * (f * (a - 1) - (1 - i) * m) - (b * f - d * m) * (J * f - i * k) := by
      rw [← wU]; ring
    rw [eQ, e]; unfold X th zz; ring
  have p : (b * f - d * m) * (((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k))
      > (a * f - m) * (k * (1 + d - i) + f * (J + c - 1)) := by
    have h1 : f * Q < 0 := mul_neg_of_pos_of_neg C.f0 Q0
    rw [id] at h1
    by_contra hc
    exact absurd h1 (not_lt.2 (mul_nonneg C.m0.le (by linarith)))
  have h2 := mul_nonneg (sub_nonneg.2 C.afm) C.EPB.le
  exact pos_of_mul_pos_right (lt_of_le_of_lt h2 p) C.w0.le

/-- **C6, C7.** -/
theorem C67 (h : (f - 1) * (a * c + b * (1 - J) - c) + d * k * (a - 1) + b * i * k + c * i * m - d * m * (1 - J) < 0) :
    f < 1 ∧ 0 < i - d + F * (f - 1) := by
  have c0 := C.c0
  have b0 := C.b0
  have k0 := C.k0
  have s00 := C.s00
  have H1 := C.H1
  have J1 := C.J1
  have J0 := C.J0
  obtain ⟨Ph1, h1⟩ : ∃ q, q = (a - 1) * (1 - J * H) + (1 - J) * (b * s0 - m) := ⟨_, rfl⟩
  obtain ⟨Ph2, h2⟩ : ∃ q, q = m * (1 - H) + k * (H * (a - 1) + b * s0 - m) := ⟨_, rfl⟩
  have cs : (1 - k) - J < c * s0 := by
    have := mul_lt_mul_of_pos_left C.s01 c0
    linarith [C.R1]
  have am1 : 0 < a - 1 - m + b * s0 := by
    have h3 : 0 < c * (a - 1 - m + b * s0) := by
      have := mul_lt_mul_of_pos_left cs b0
      linarith [C.del]
    exact pos_of_mul_pos_right h3 c0.le
  have P1 : 0 < Ph1 := by
    have h3 : (1 - J) * (a - 1) ≤ (a - 1) * (1 - J * H) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H1.le J0.le) (sub_nonneg.2 C.a1.le)
      linarith
    have := mul_pos (sub_pos.2 J1) am1
    rw [h1]; linarith
  have P2 : 0 < Ph2 := by
    have h3 : 0 < H * (a - 1 - m) + b * s0 := by
      have h4 : 0 < c * (H * (a - 1 - m) + b * s0) := by
        have h5 := mul_lt_mul_of_pos_left C.del C.H0
        rw [mul_zero] at h5
        have h6 : c * s0 = (1 - k) - J * H := by linarith [C.e1]
        have h7 : 0 < b * (1 - k) * (1 - H) := mul_pos (mul_pos b0 (sub_pos.2 C.k1)) (sub_pos.2 H1)
        have e : c * (H * (a - 1 - m) + b * s0) = H * (c * (a - 1 - m) - b * (J + k - 1)) + b * (1 - k) * (1 - H) := by
          linear_combination b * h6
        rw [e]; linarith
      exact pos_of_mul_pos_right h4 c0.le
    have h8 : k * (m * (1 - H)) ≤ m * (1 - H) := by
      have := mul_le_mul_of_nonneg_right C.k1.le (mul_nonneg C.m0.le (sub_nonneg.2 H1.le))
      linarith
    have := mul_pos k0 h3
    rw [h2]; linarith
  have C6 : s0 * ((f - 1) * (a * c + b * (1 - J) - c) + d * k * (a - 1) + b * i * k + c * i * m - d * m * (1 - J))
      = (f - 1) * Ph1 + i * Ph2 := by
    have E1 := C.e1
    have E2 := C.e2
    rw [h1, h2]
    grobner
  have neg : (f - 1) * Ph1 + i * Ph2 < 0 := by rw [← C6]; exact mul_neg_of_pos_of_neg s00 h
  have f1 : f < 1 := by
    by_contra hc
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) P1.le
    linarith [mul_pos C.i0 P2]
  refine ⟨f1, ?_⟩
  obtain ⟨Bz, hB⟩ : ∃ q, q = 1 - J * H - s0 * (1 - J) := ⟨_, rfl⟩
  have B0 : 0 < Bz := by
    have h3 := mul_lt_mul_of_pos_right C.s0' (sub_pos.2 J1)
    have h4 := mul_lt_mul_of_pos_left H1 J0
    rw [hB]; linarith
  have id : s0 * k * (i - d + F * (f - 1)) = (1 - f) * Bz - i * k * (H - s0) := by
    have E1 := C.e1
    have E2 := C.e2
    have hF := C.hF
    rw [hB]
    grobner
  have p : 0 < (1 - f) * Bz - i * k * (H - s0) := by
    rcases le_or_gt H s0 with q | q
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg C.i0.le k0.le) (sub_nonpos.2 q)
      linarith [mul_pos (sub_pos.2 f1) B0]
    have I18 : Ph2 * Bz - k * Ph1 * (H - s0) = (1 - H) * s0 * (k * (a - 1 + b) + m * (J + c - 1)) := by
      have E1 := C.e1
      rw [h1, h2, hB]
      grobner
    have pos : 0 < k * (a - 1 + b) + m * (J + c - 1) := by
      have := mul_pos k0 (sub_pos.2 C.a1)
      linarith [C.front]
    have h3 : k * Ph1 * (H - s0) ≤ Ph2 * Bz := by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 H1.le) s00.le) pos.le
      linarith
    have h4 : i * Ph2 < (1 - f) * Ph1 := by linarith
    have h5 := mul_lt_mul_of_pos_right h4 B0
    have h6 := mul_le_mul_of_nonneg_left h3 C.i0.le
    have h7 : (i * k * (H - s0)) * Ph1 < ((1 - f) * Bz) * Ph1 := by linarith
    have := lt_of_mul_lt_mul_right h7 P1.le
    linarith
  rw [← id] at p
  exact pos_of_mul_pos_right p (mul_nonneg s00.le k0.le)

/-- **C8.** -/
theorem C8 (h : 1 < f ∨ i - d + F * (f - 1) < 0) : H * (J * d + i * c) ≤ d := by
  have e : d - H * (J * d + i * c) = k * d - c * (1 - f) := by linear_combination (-d) * C.e1 - c * C.e2
  suffices 0 ≤ k * d - c * (1 - f) by linarith
  have k0 := C.k0
  have c0 := C.c0
  rcases lt_or_ge 1 f with q | q
  · linarith [mul_pos k0 C.d0, mul_pos c0 (sub_pos.2 q)]
  have Z : i - d + F * (f - 1) < 0 := h.resolve_left (not_lt.2 q)
  have y : 0 ≤ 1 - f := sub_nonneg.2 q
  have id : s0 * k * (i - d + F * (f - 1)) = (1 - f) * (1 - J * H - s0 * (1 - J)) - i * k * (H - s0) := by
    have E1 := C.e1
    have E2 := C.e2
    have hF := C.hF
    grobner
  have p : (1 - f) * (1 - J * H - s0 * (1 - J)) < i * k * (H - s0) := by
    have := mul_neg_of_pos_of_neg (mul_pos C.s00 k0) Z
    linarith
  have h1 : (H - s0) * (1 - J) ≤ 1 - J * H - s0 * (1 - J) := by linarith [C.H1]
  have B0 : 0 ≤ 1 - J * H - s0 * (1 - J) := by
    have h3 := mul_le_mul_of_nonneg_right C.s0'.le (sub_nonneg.2 C.J1.le)
    have h4 := mul_le_mul_of_nonneg_left C.H1.le C.J0.le
    linarith
  have Hs : 0 < H - s0 := by
    have h2 : 0 < i * k * (H - s0) := lt_of_le_of_lt (mul_nonneg y B0) p
    exact pos_of_mul_pos_right h2 (mul_nonneg C.i0.le k0.le)
  have h2 : (1 - f) * (1 - J) < i * k := by
    have h3 := mul_le_mul_of_nonneg_left h1 y
    have h4 : ((1 - f) * (1 - J)) * (H - s0) < (i * k) * (H - s0) := by linarith
    exact lt_of_mul_lt_mul_right h4 Hs.le
  have kZ : k * (i - d + F * (f - 1)) = k * i - k * d - (1 - J - c) * (1 - f) := by
    linear_combination (f - 1) * C.hF
  have := mul_neg_of_pos_of_neg k0 Z
  have := mul_nonneg C.J0.le y
  linarith

end Hy

/-- The hypotheses are satisfiable. -/
example : Hy (561 / 100) (173 / 50) (51 / 25) (39 / 50) (43 / 25) (157 / 100) (93 / 100) (67 / 50) (1 / 20) (229 / 696) (223 / 464) (989 / 4152) (10949 / 2076) (-35840 / 9617) (-40563 / 4894) (-67889 / 19234) (-16773 / 4894) (-127 / 5) (-13 / 31) := by
  constructor <;> norm_num

end MinimalityExtra.SecondHeight
