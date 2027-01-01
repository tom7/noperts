module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines
public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne
public import MinimalityExtra.PentagonalBipyramid.NonpositiveSecondHeightNumbers
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A narrow vertex with the letter of the face `126` not positive

A bipyramid over a pentagon with a narrow vertex, two hidden faces, `0 < H`, `1 ≤ c + k` and `b (1 - f) + d (m - a) ≤ 0` is locally Rupert:
five pairs of outlines (`C'`, `N1`, `N2`, `O`, `P'`) cover the cases.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.SecondHeight

open RingAndQuadrilateral SweepThroughAFace PairOfOutlines OutlinePairsOfABipyramid PairsOfRows
open MinimalityExtra.PentagonalBipyramid StoppedWall

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N u v F I : ℝ}

/-- The solid and the case. -/
structure Sol (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k R H s0 s1 G N u v F I : ℝ) : Prop where
  W : StoppedWall.Ring x U V a b m i d f J c k
  hf : ∀ t, Form x (nrm U V t) fun p e g => fv b m R s1 u G F H s0 N v I ![p, e, g] t
  C : Hy a b m i d f J c k H s0 s1 R G N u v F I

private def Goal (x : Fin 7 → ℝ³) : Prop := ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- The closer: two outlines, one strict turn each. -/
private theorem cl (S : Sol x U V a b m i d f J c k R H s0 s1 G N u v F I) {k' l : ℕ}
    (r : Fin (k' + 3) → Fin 7) (r' : Fin (l + 3) → Fin 7) (inj : Function.Injective r) (inj' : Function.Injective r')
    (vis hid : Fin (k' + 3) → Fin 10) (vis' hid' : Fin (l + 3) → Fin 10)
    (comb : ∀ q, r q ∈ StoppedWall.ringFaces (vis q) ∧ r q ∈ StoppedWall.ringFaces (hid q) ∧ r (q + 1) ∈ StoppedWall.ringFaces (vis q) ∧
      r (q + 1) ∈ StoppedWall.ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ StoppedWall.ringFaces (vis q) ∨ j ∉ StoppedWall.ringFaces (hid q))
    (comb' : ∀ q, r' q ∈ StoppedWall.ringFaces (vis' q) ∧ r' q ∈ StoppedWall.ringFaces (hid' q) ∧ r' (q + 1) ∈ StoppedWall.ringFaces (vis' q) ∧
      r' (q + 1) ∈ StoppedWall.ringFaces (hid' q) ∧ ∀ j, j ≠ r' q → j ≠ r' (q + 1) → j ∉ StoppedWall.ringFaces (vis' q) ∨ j ∉ StoppedWall.ringFaces (hid' q))
    (v0 dv w0 dw : Fin 3 → ℝ)
    (pv : ∀ j, 0 < fv b m R s1 u G F H s0 N v I v0 (vis j) ∨ 0 ≤ fv b m R s1 u G F H s0 N v I v0 (vis j) ∧ 0 < fv b m R s1 u G F H s0 N v I dv (vis j))
    (nv : ∀ j, fv b m R s1 u G F H s0 N v I v0 (hid j) < 0 ∨ fv b m R s1 u G F H s0 N v I v0 (hid j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dv (hid j) < 0)
    (pw : ∀ j, 0 < fv b m R s1 u G F H s0 N v I w0 (vis' j) ∨ 0 ≤ fv b m R s1 u G F H s0 N v I w0 (vis' j) ∧ 0 < fv b m R s1 u G F H s0 N v I dw (vis' j))
    (nw : ∀ j, fv b m R s1 u G F H s0 N v I w0 (hid' j) < 0 ∨ fv b m R s1 u G F H s0 N v I w0 (hid' j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dw (hid' j) < 0)
    (j0 : Fin (k' + 3)) (h0 : Tn a b m i d f J c k r j0 v0 ≠ 0) (j1 : Fin (l + 3)) (h1 : Tn a b m i d f J c k r' j1 w0 ≠ 0)
    (hw : ∀ j, 0 ≤ Tn a b m i d f J c k r j0 v0 * Tn a b m i d f J c k r j w0)
    (hv : ∀ j, Tn a b m i d f J c k r' j1 w0 * Tn a b m i d f J c k r' j v0 < 0 ∨
      Tn a b m i d f J c k r' j1 w0 * Tn a b m i d f J c k r' j v0 ≤ 0 ∧ Tn a b m i d f J c k r' j1 w0 * Tn a b m i d f J c k r' j dv ≤ 0) :
    Goal x := by
  refine two S.W S.hf r r' inj inj' vis hid vis' hid' comb comb' v0 dv w0 dw pv nv pw nw
    (Tn a b m i d f J c k r j0 v0) (-Tn a b m i d f J c k r' j1 w0) j0 (mul_self_pos.2 h0) hw (fun j => ?_) j1 ?_
  · rcases hv j with h | ⟨h, h'⟩
    · exact .inl (by rw [neg_mul]; exact neg_pos.2 h)
    · exact .inr ⟨by rw [neg_mul]; exact neg_nonneg.2 h, by rw [neg_mul]; exact neg_nonneg.2 h'⟩
  · rw [neg_mul]; exact neg_neg_of_pos (mul_self_pos.2 h1)

/-! ### The turns of the outlines -/

section Turns
variable (a b m i d f J c k)
variable (y : Fin 3 → ℝ)

private theorem t526 (a0 : a ≠ 0) : turnOf a b m i d f J c k 5 2 6 (y 0) (y 1) (y 2) = (-b * y 0 + (a - 1 - m) * y 1 - b * y 2) / a := T526 a0 _ _ _
private theorem t052 (a0 : a ≠ 0) : turnOf a b m i d f J c k 0 5 2 (y 0) (y 1) (y 2)
    = (-(c * m + b * k) * y 0 + (-m + J * m - k + a * k) * y 1 + (-b + J * b + c - a * c) * y 2) / a := T052 a0 _ _ _
private theorem t260 (a0 : a ≠ 0) : turnOf a b m i d f J c k 2 6 0 (y 0) (y 1) (y 2)
    = ((b * k + c * m - b - a * c) * y 0 + (k - 1 + a * J - J * m) * y 1 - (c + J * b) * y 2) / a := T260 a0 _ _ _
private theorem t605 : turnOf a b m i d f J c k 6 0 5 (y 0) (y 1) (y 2) = (J + k - 1) * y 1 - c * (y 0 + y 2) := T605 _ _ _
private theorem t123 (a0 : a ≠ 0) : turnOf a b m i d f J c k 1 2 3 (y 0) (y 1) (y 2)
    = ((b * f - d * m) * y 0 + (f - i * m) * y 1 - (i * b - d) * y 2) / a := T123 a0 _ _ _
private theorem t234 (a0 : a ≠ 0) : turnOf a b m i d f J c k 2 3 4 (y 0) (y 1) (y 2) = (m * y 0 - y 2) / a := T234 a0 _ _ _
private theorem t346 : turnOf a b m i d f J c k 3 4 6 (y 0) (y 1) (y 2) = y 0 := T346 _ _ _
private theorem t461 : turnOf a b m i d f J c k 4 6 1 (y 0) (y 1) (y 2) = (1 + d - f) * y 0 + i * (y 1 + y 2) := T461 _ _ _
private theorem t612 (a0 : a ≠ 0) : turnOf a b m i d f J c k 6 1 2 (y 0) (y 1) (y 2)
    = ((a * d + b * f - d * m - b) * y 0 + (f - i * m - 1 + i * a) * y 1 - (i * b - d) * y 2) / a := T612 a0 _ _ _
private theorem t615 : turnOf a b m i d f J c k 6 1 5 (y 0) (y 1) (y 2) = d * (y 0 + y 2) + (f + i - 1) * y 1 := T615 _ _ _
private theorem t043 : turnOf a b m i d f J c k 0 4 3 (y 0) (y 1) (y 2) = J * y 2 - k * y 0 := T043 _ _ _
private theorem t432 (a0 : a ≠ 0) : turnOf a b m i d f J c k 4 3 2 (y 0) (y 1) (y 2) = (y 2 - m * y 0) / a := T432 a0 _ _ _
private theorem t326 (a0 : a ≠ 0) : turnOf a b m i d f J c k 3 2 6 (y 0) (y 1) (y 2) = -(b * y 0 + y 1) / a := T326 a0 _ _ _
private theorem t604 : turnOf a b m i d f J c k 6 0 4 (y 0) (y 1) (y 2) = (1 - c - k) * y 0 + J * (y 1 + y 2) := T604 _ _ _
private theorem t012 (a0 : a ≠ 0) : turnOf a b m i d f J c k 0 1 2 (y 0) (y 1) (y 2) = Hy.ABC a b m i d f J c k (y 0) (y 1) (y 2) / a := by
  simp [turnOf, cp, ce, cg, Hy.ABC, Hy.X, Hy.th, Hy.zz]; field_simp; ring
private theorem t340 : turnOf a b m i d f J c k 3 4 0 (y 0) (y 1) (y 2) = k * y 0 - J * y 2 := by
  simp [turnOf, cp, ce, cg]
private theorem t401 : turnOf a b m i d f J c k 4 0 1 (y 0) (y 1) (y 2) = Hy.EAB i d f J c k (y 0) (y 1) (y 2) := by
  simp [turnOf, cp, ce, cg, Hy.EAB]; ring
private theorem t154 : turnOf a b m i d f J c k 1 5 4 (y 0) (y 1) (y 2) = f * (y 0 + y 1) + (1 + d - i) * y 2 := by
  simp [turnOf, cp, ce, cg]; ring
private theorem t546 : turnOf a b m i d f J c k 5 4 6 (y 0) (y 1) (y 2) = y 0 + y 1 + y 2 := by
  simp [turnOf, cp, ce, cg]; ring

end Turns

/-! ### The outlines -/

private def APCQ : Fin 4 → Fin 7 := ![0, 5, 2, 6]
private def BCDEQ : Fin 5 → Fin 7 := ![1, 2, 3, 4, 6]
private def ABCDE : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
private def BPEQ : Fin 4 → Fin 7 := ![1, 5, 4, 6]
private def AEDCQ : Fin 5 → Fin 7 := ![0, 4, 3, 2, 6]

private theorem tAPCQ (a0 : a ≠ 0) (y : Fin 3 → ℝ) :
    Tn a b m i d f J c k APCQ 0 y = (-(c * m + b * k) * y 0 + (-m + J * m - k + a * k) * y 1 + (-b + J * b + c - a * c) * y 2) / a ∧
    Tn a b m i d f J c k APCQ 1 y = (-b * y 0 + (a - 1 - m) * y 1 - b * y 2) / a ∧
    Tn a b m i d f J c k APCQ 2 y = ((b * k + c * m - b - a * c) * y 0 + (k - 1 + a * J - J * m) * y 1 - (c + J * b) * y 2) / a ∧
    Tn a b m i d f J c k APCQ 3 y = (J + k - 1) * y 1 - c * (y 0 + y 2) :=
  ⟨t052 _ _ _ _ _ _ _ _ _ y a0, t526 _ _ _ _ _ _ _ _ _ y a0, t260 _ _ _ _ _ _ _ _ _ y a0, t605 _ _ _ _ _ _ _ _ _ y⟩

private theorem tBCDEQ (a0 : a ≠ 0) (y : Fin 3 → ℝ) :
    Tn a b m i d f J c k BCDEQ 0 y = ((b * f - d * m) * y 0 + (f - i * m) * y 1 - (i * b - d) * y 2) / a ∧
    Tn a b m i d f J c k BCDEQ 1 y = (m * y 0 - y 2) / a ∧
    Tn a b m i d f J c k BCDEQ 2 y = y 0 ∧
    Tn a b m i d f J c k BCDEQ 3 y = (1 + d - f) * y 0 + i * (y 1 + y 2) ∧
    Tn a b m i d f J c k BCDEQ 4 y = ((a * d + b * f - d * m - b) * y 0 + (f - i * m - 1 + i * a) * y 1 - (i * b - d) * y 2) / a :=
  ⟨t123 _ _ _ _ _ _ _ _ _ y a0, t234 _ _ _ _ _ _ _ _ _ y a0, t346 _ _ _ _ _ _ _ _ _ y, t461 _ _ _ _ _ _ _ _ _ y, t612 _ _ _ _ _ _ _ _ _ y a0⟩

private theorem tABCDE (a0 : a ≠ 0) (y : Fin 3 → ℝ) :
    Tn a b m i d f J c k ABCDE 0 y = Hy.ABC a b m i d f J c k (y 0) (y 1) (y 2) / a ∧
    Tn a b m i d f J c k ABCDE 1 y = ((b * f - d * m) * y 0 + (f - i * m) * y 1 - (i * b - d) * y 2) / a ∧
    Tn a b m i d f J c k ABCDE 2 y = (m * y 0 - y 2) / a ∧
    Tn a b m i d f J c k ABCDE 3 y = k * y 0 - J * y 2 ∧
    Tn a b m i d f J c k ABCDE 4 y = Hy.EAB i d f J c k (y 0) (y 1) (y 2) :=
  ⟨t012 _ _ _ _ _ _ _ _ _ y a0, t123 _ _ _ _ _ _ _ _ _ y a0, t234 _ _ _ _ _ _ _ _ _ y a0, t340 _ _ _ _ _ _ _ _ _ y,
    t401 _ _ _ _ _ _ _ _ _ y⟩

private theorem tBPEQ (y : Fin 3 → ℝ) :
    Tn a b m i d f J c k BPEQ 0 y = f * (y 0 + y 1) + (1 + d - i) * y 2 ∧
    Tn a b m i d f J c k BPEQ 1 y = y 0 + y 1 + y 2 ∧
    Tn a b m i d f J c k BPEQ 2 y = (1 + d - f) * y 0 + i * (y 1 + y 2) ∧
    Tn a b m i d f J c k BPEQ 3 y = d * (y 0 + y 2) + (f + i - 1) * y 1 :=
  ⟨t154 _ _ _ _ _ _ _ _ _ y, t546 _ _ _ _ _ _ _ _ _ y, t461 _ _ _ _ _ _ _ _ _ y, t615 _ _ _ _ _ _ _ _ _ y⟩

private theorem tAEDCQ (a0 : a ≠ 0) (y : Fin 3 → ℝ) :
    Tn a b m i d f J c k AEDCQ 0 y = J * y 2 - k * y 0 ∧
    Tn a b m i d f J c k AEDCQ 1 y = (y 2 - m * y 0) / a ∧
    Tn a b m i d f J c k AEDCQ 2 y = -(b * y 0 + y 1) / a ∧
    Tn a b m i d f J c k AEDCQ 3 y = ((b * k + c * m - b - a * c) * y 0 + (k - 1 + a * J - J * m) * y 1 - (c + J * b) * y 2) / a ∧
    Tn a b m i d f J c k AEDCQ 4 y = (1 - c - k) * y 0 + J * (y 1 + y 2) :=
  ⟨t043 _ _ _ _ _ _ _ _ _ y, t432 _ _ _ _ _ _ _ _ _ y a0, t326 _ _ _ _ _ _ _ _ _ y a0, t260 _ _ _ _ _ _ _ _ _ y a0,
    t604 _ _ _ _ _ _ _ _ _ y⟩

private theorem injAPCQ : Function.Injective APCQ := by unfold APCQ; decide
private theorem injBCDEQ : Function.Injective BCDEQ := by unfold BCDEQ; decide
private theorem injABCDE : Function.Injective ABCDE := by unfold ABCDE; decide
private theorem injBPEQ : Function.Injective BPEQ := by unfold BPEQ; decide
private theorem injAEDCQ : Function.Injective AEDCQ := by unfold AEDCQ; decide

/-! ### The facts about the views -/

namespace Sol

variable (S : Sol x U V a b m i d f J c k R H s0 s1 G N u v F I)
include S

/-- The values of the faces at `A - Q`, apart from the zeros. -/
private theorem BCQ_A : N * J + v * c + k - 1 < 0 := by
  have C := S.C
  have vle : v ≤ 0 := by
    have h : v * b ≤ 0 := by rw [C.hv]; linarith [C.N0, C.am]
    by_contra hc
    exact absurd h (not_le.2 (mul_pos (not_le.1 hc) C.b0))
  have h1 := mul_nonpos_of_nonpos_of_nonneg C.N0 C.J0.le
  have h2 := mul_nonpos_of_nonpos_of_nonneg vle C.c0.le
  linarith [C.k1]

/-- **C'.** -/
private theorem leafC (BA : 0 < J + u * c + G * (k - 1)) (n : a ≤ (-N) * (b - m * F - 1)) : Goal x := by
  have C := S.C
  have a0 := C.a0
  have b0 := C.b0
  have n0 : 0 < -N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sub_nonneg.2 C.T1.le)
    linarith
  have W1 := C.C1 BA.le
  have EQ := C.EQB n
  obtain ⟨t, ht⟩ : ∃ t, t = a / (-N) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos a0 n0
  have Nt : N * t = -a := by
    have h0 : N ≠ 0 := by intro e; rw [e] at n0; simp at n0
    rw [ht]; field_simp
  have tT : t ≤ b - m * F - 1 := by rw [ht, div_le_iff₀ n0]; linarith
  rw [← ht] at EQ
  -- the faces at `w`
  have w0 : 0 < R * (1 + t) + s1 * (-b) + m := by
    have := mul_pos (show (0 : ℝ) < R by linarith [C.R2]) (show 0 < 1 + t by linarith)
    linarith [C.mb]
  have w1 : 0 < (1 + t) + u * (-b) + G * m := by
    have e : (1 + t) + u * (-b) + G * m = a + t := by linear_combination -C.hu
    rw [e]; linarith
  have w2 : -(m / b) * (-b) - m = 0 := by field_simp; ring
  have w4 : (1 + t) + (-b) + F * m ≤ 0 := by linarith
  have w5 : 0 < H * (1 + t) + s0 * (-b) + m := by linarith [C.S0, mul_pos C.H0 t0]
  have w6 : N * (1 + t) + v * (-b) + m = 0 := by linear_combination Nt - C.hv
  have w7 : -(1 + t) - (-b) / b < 0 := by
    have e : (-b) / b = -1 := by field_simp
    rw [e]; linarith
  have w9 : I * (1 + t) + (-b) + m < 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg C.I0 t0.le
    linarith [C.Ib]
  -- the faces at `A - Q`
  have v0' : 0 < R * J + s1 * c + (k - 1) := by
    have e : R * J + s1 * c + (k - 1) = R - 1 := by linear_combination -C.hR
    rw [e]; linarith [C.R2]
  have v2 : 0 < -(m / b) * c - (k - 1) := by
    have e : -(m / b) * c - (k - 1) = (b * (1 - k) - c * m) / b := by field_simp; ring
    rw [e]; exact div_pos W1 b0
  have v3 : 0 < -(k - 1) := by linarith [C.k1]
  have v4 : 0 < J + c + F * (k - 1) := by
    have e : J + c + F * (k - 1) = 1 - F := by linear_combination C.hF
    rw [e]; linarith [C.F1]
  have v5 : H * J + s0 * c + (k - 1) = 0 := by linear_combination C.e1
  have v6 := S.BCQ_A
  have v7 : -J - c / b < 0 := by
    have := div_nonneg C.c0.le b0.le
    linarith [C.J0]
  have v8 : -J < 0 := by linarith [C.J0]
  have v9 : I * J + c + (k - 1) = 0 := by linear_combination C.hI
  have d2 : -(m / b) * 0 - 1 < 0 := by simp
  have d4 : (-1 : ℝ) + 0 + F * 1 < 0 := by linarith [C.F1]
  have d6 : 0 < N * (-1) + v * 0 + 1 := by linarith [C.N0]
  -- the derivative at `A - Q`
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * c ≤ J * (1 - H) ∧ δ * (c + J * b) ≤ J * (a - m + b * s0 - H) := by
    have p1 : 0 < J * (1 - H) / c := div_pos (mul_pos C.J0 (sub_pos.2 C.H1)) C.c0
    have q : 0 < c + J * b := add_pos C.c0 (mul_pos C.J0 b0)
    have p2 : 0 < J * (a - m + b * s0 - H) / (c + J * b) := by
      have : 0 < a - m + b * s0 - H := by
        have h3 : 0 < c * (a - 1 - m + b * s0) := by
          have h4 : (1 - k) - J < c * s0 := by
            have := mul_lt_mul_of_pos_left C.s01 C.c0
            linarith [C.R1]
          have := mul_lt_mul_of_pos_left h4 b0
          linarith [C.del]
        linarith [pos_of_mul_pos_right h3 C.c0.le, C.H1]
      exact div_pos (mul_pos C.J0 this) q
    refine ⟨min (J * (1 - H) / c) (J * (a - m + b * s0 - H) / (c + J * b)), lt_min p1 p2, ?_, ?_⟩
    · exact (le_div_iff₀ C.c0).1 (min_le_left _ _)
    · exact (le_div_iff₀ q).1 (min_le_right _ _)
  obtain ⟨z, hz⟩ : ∃ z, z = s0 - δ := ⟨_, rfl⟩
  have z1 : z < s0 := by linarith
  have z2 : z < 1 := z1.trans C.s0'
  have zc : (1 - k) - J ≤ c * z := by
    have e : c * z = (1 - k) - J * H - δ * c := by rw [hz]; linear_combination C.e1
    rw [e]; linarith
  have za : (1 - k) - J * (a - m) ≤ z * (c + J * b) := by
    have e : z * (c + J * b) = (1 - k) - J * H + J * b * s0 - δ * (c + J * b) := by rw [hz]; linear_combination C.e1
    rw [e]; linarith
  have q5 : 0 < H * 0 + s0 * 1 + -z := by linarith
  have q9 : 0 < I * 0 + 1 + -z := by linarith
  refine cl S BCDEQ APCQ injBCDEQ injAPCQ ![1, 2, 3, 9, 5] ![6, 7, 8, 8, 6] ![0, 1, 6, 5] ![4, 2, 7, 9]
    (by unfold BCDEQ ringFaces; decide) (by unfold APCQ ringFaces; decide)
    ![J, c, k - 1] ![0, 1, -z] ![1 + t, -b, m] ![-1, 0, 1] ?pv ?nv ?pw ?nw 2 ?hs0 1 ?hs1 ?hw ?hv
  case pv =>
    intro j; fin_cases j
    exacts [.inl BA, .inl v2, .inl v3, .inr ⟨v9.ge, q9⟩, .inr ⟨v5.ge, q5⟩]
  case nv =>
    intro j; fin_cases j
    exacts [.inl (by change N * J + v * c + (k - 1) < 0; linarith), .inl v7, .inl v8, .inl v8,
      .inl (by change N * J + v * c + (k - 1) < 0; linarith)]
  case pw =>
    intro j; fin_cases j
    exacts [.inl w0, .inl w1, .inr ⟨w6.ge, d6⟩, .inl w5]
  case nw =>
    intro j; fin_cases j
    exacts [.inr ⟨w4, d4⟩, .inr ⟨w2.le, d2⟩, .inl w7, .inl w9]
  case hs0 =>
    rw [(tBCDEQ a0.ne' _).2.2.1]; exact C.J0.ne'
  case hs1 =>
    rw [(tAPCQ a0.ne' _).2.1]
    refine (div_neg_of_neg_of_pos ?_ a0).ne
    change -b * (1 + t) + (a - 1 - m) * (-b) - b * m < 0
    linarith [mul_pos b0 (add_pos a0 t0)]
  case hw =>
    intro j
    rw [(tBCDEQ a0.ne' _).2.2.1]
    refine mul_nonneg C.J0.le ?_
    obtain ⟨e0, e1, e2, e3, e4⟩ := tBCDEQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![1 + t, -b, m]
    fin_cases j
    · refine le_of_le_of_eq (div_nonneg (mul_nonneg C.w0.le t0.le) a0.le) (Eq.trans ?_ e0.symm)
      congr 1; change _ = (b * f - d * m) * (1 + t) + (f - i * m) * (-b) - (i * b - d) * m; ring
    · refine le_of_le_of_eq (div_nonneg (mul_nonneg C.m0.le t0.le) a0.le) (Eq.trans ?_ e1.symm)
      congr 1; change _ = m * (1 + t) - m; ring
    · exact le_of_le_of_eq (show (0 : ℝ) ≤ 1 + t by linarith) e2.symm
    · refine le_of_le_of_eq EQ (Eq.trans ?_ e3.symm)
      change _ = (1 + d - f) * (1 + t) + i * (-b + m); ring
    · have z : (a * d + b * f - d * m - b) * (1 + t) + (f - i * m - 1 + i * a) * (-b) - (i * b - d) * m = 0 := by
        have h0 : N ≠ 0 := by intro e; rw [e] at n0; simp at n0
        have h : N * ((a * d + b * f - d * m - b) * (1 + t) + (f - i * m - 1 + i * a) * (-b) - (i * b - d) * m) = 0 := by
          linear_combination (a * d + b * f - d * m - b) * Nt + (-a) * C.hN
        exact (mul_eq_zero.1 h).resolve_left h0
      refine le_of_eq (Eq.symm (e4.trans ?_))
      rw [div_eq_zero_iff]; exact .inl z
  case hv =>
    intro j
    rw [(tAPCQ a0.ne' _).2.1]
    have neg : (-b * ![1 + t, -b, m] 0 + (a - 1 - m) * ![1 + t, -b, m] 1 - b * ![1 + t, -b, m] 2) / a < 0 := by
      refine div_neg_of_neg_of_pos ?_ a0
      change -b * (1 + t) + (a - 1 - m) * (-b) - b * m < 0
      linarith [mul_pos b0 (add_pos a0 t0)]
    obtain ⟨e0, e1, e2, e3⟩ := tAPCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![J, c, k - 1]
    obtain ⟨g0, g1, g2, g3⟩ := tAPCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![0, 1, -z]
    have P : 0 ≤ Tn a b m i d f J c k APCQ j ![J, c, k - 1] ∧ (Tn a b m i d f J c k APCQ j ![J, c, k - 1] = 0 → 0 ≤ Tn a b m i d f J c k APCQ j ![0, 1, -z]) := by
      have del : (-(c * m + b * k) * J + (-m + J * m - k + a * k) * c + (-b + J * b + c - a * c) * (k - 1)) / a
          = (c * (a - 1 - m) - b * (J + k - 1)) / a := by congr 1; ring
      have del' : (-b * J + (a - 1 - m) * c - b * (k - 1)) / a = (c * (a - 1 - m) - b * (J + k - 1)) / a := by congr 1; ring
      have dp := div_pos C.del a0
      fin_cases j
      · have h : 0 < Tn a b m i d f J c k APCQ 0 ![J, c, k - 1] := lt_of_lt_of_eq dp (e0.trans del).symm
        exact ⟨h.le, fun q => absurd q h.ne'⟩
      · have h : 0 < Tn a b m i d f J c k APCQ 1 ![J, c, k - 1] := lt_of_lt_of_eq dp (e1.trans del').symm
        exact ⟨h.le, fun q => absurd q h.ne'⟩
      · refine ⟨le_of_eq (Eq.symm (e2.trans ?_)), fun _ => le_of_le_of_eq (div_nonneg ?_ a0.le) g2.symm⟩
        · rw [div_eq_zero_iff]; left
          change (b * k + c * m - b - a * c) * J + (k - 1 + a * J - J * m) * c - (c + J * b) * (k - 1) = 0
          ring
        · change 0 ≤ (b * k + c * m - b - a * c) * 0 + (k - 1 + a * J - J * m) * 1 - (c + J * b) * (-z)
          linarith
      · refine ⟨le_of_eq (Eq.symm (e3.trans ?_)), fun _ => le_of_le_of_eq ?_ g3.symm⟩
        · change (J + k - 1) * c - c * (J + (k - 1)) = 0; ring
        · change 0 ≤ (J + k - 1) * 1 - c * (0 + -z)
          linarith
    rcases P.1.lt_or_eq with h | h
    · exact .inl (mul_neg_of_neg_of_pos neg h)
    · exact .inr ⟨by rw [← h, mul_zero], mul_nonpos_of_nonpos_of_nonneg neg.le (P.2 h.symm)⟩

/-- **N1.** -/
private theorem leafN1 (BA : 0 < J + u * c + G * (k - 1)) (A1 : 0 < Hy.ABC a b m i d f J c k (b - m * F) (-b) m)
    (n : (-N) * (b - m * F - 1) < a) : Goal x := by
  have C := S.C
  have a0 := C.a0
  have b0 := C.b0
  have W1 := C.C1 BA.le
  have T1 := C.T1
  obtain ⟨T, hT⟩ : ∃ T, T = b - m * F := ⟨_, rfl⟩
  rw [← hT] at A1 n T1
  have al : 0 < k * T - m * J := by rw [hT]; exact C.al
  -- the faces at `w`
  have w0 : 0 < R * T + s1 * (-b) + m := by
    have := mul_lt_mul C.R2 le_rfl (show (0 : ℝ) < T by linarith) (by linarith [C.R2])
    have := mul_lt_mul_of_pos_left T1 (show (0 : ℝ) < R by linarith [C.R2])
    linarith [C.mb, C.R2]
  have w1 : 0 < T + u * (-b) + G * m := by
    have e : T + u * (-b) + G * m = T + a - 1 := by linear_combination -C.hu
    rw [e]; linarith [C.a1]
  have w2 : -(m / b) * (-b) - m = 0 := by field_simp; ring
  have w4 : T + (-b) + F * m = 0 := by rw [hT]; ring
  have w5 : 0 < H * T + s0 * (-b) + m := by
    have := mul_lt_mul_of_pos_left T1 C.H0
    linarith [C.S0]
  have w6 : 0 < N * T + v * (-b) + m := by
    have e : N * T + v * (-b) + m = N * (T - 1) + a := by linear_combination -C.hv
    rw [e]; linarith
  have w7 : -T - (-b) / b < 0 := by
    have e : (-b) / b = -1 := by field_simp
    rw [e]; linarith
  have w9 : I * T + (-b) + m < 0 := by
    have := mul_le_mul_of_nonpos_left T1.le C.I0
    linarith [C.Ib]
  -- the faces at `A - Q`
  have v0' : 0 < R * J + s1 * c + (k - 1) := by
    have e : R * J + s1 * c + (k - 1) = R - 1 := by linear_combination -C.hR
    rw [e]; linarith [C.R2]
  have v2 : 0 < -(m / b) * c - (k - 1) := by
    have e : -(m / b) * c - (k - 1) = (b * (1 - k) - c * m) / b := by field_simp; ring
    rw [e]; exact div_pos W1 b0
  have v3 : 0 < -(k - 1) := by linarith [C.k1]
  have v4 : 0 < J + c + F * (k - 1) := by
    have e : J + c + F * (k - 1) = 1 - F := by linear_combination C.hF
    rw [e]; linarith [C.F1]
  have v5 : H * J + s0 * c + (k - 1) = 0 := by linear_combination C.e1
  have v6 := S.BCQ_A
  have v7 : -J - c / b < 0 := by
    have := div_nonneg C.c0.le b0.le
    linarith [C.J0]
  have v8 : -J < 0 := by linarith [C.J0]
  have v9 : I * J + c + (k - 1) = 0 := by linear_combination C.hI
  have d2 : -(m / b) * 0 - 1 < 0 := by simp
  have d4 : (-1 : ℝ) + 0 + F * 1 < 0 := by linarith [C.F1]
  -- the derivative at `A - Q`
  obtain ⟨z, z1, zc, za⟩ : ∃ z : ℝ, z ≤ 0 ∧ c * z ≤ (1 - k) - J ∧ z * (c + J * b) ≤ (1 - k) - J * (a - m) := by
    have q : 0 < c + J * b := add_pos C.c0 (mul_pos C.J0 b0)
    refine ⟨min 0 (min (((1 - k) - J) / c) (((1 - k) - J * (a - m)) / (c + J * b))), min_le_left _ _, ?_, ?_⟩
    · have h := (le_div_iff₀ C.c0).1 (le_trans (min_le_right 0 _) (min_le_left (((1 - k) - J) / c) (((1 - k) - J * (a - m)) / (c + J * b))))
      linarith
    · exact (le_div_iff₀ q).1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have z2 : z < s0 := lt_of_le_of_lt z1 C.s00
  have q5 : H * 0 + s0 * (-1) + z < 0 := by linarith
  have q9 : I * 0 + (-1) + z < 0 := by linarith
  refine cl S ABCDE APCQ injABCDE injAPCQ ![0, 1, 2, 3, 4] ![5, 6, 7, 8, 9] ![0, 1, 6, 5] ![4, 2, 7, 9]
    (by unfold ABCDE ringFaces; decide) (by unfold APCQ ringFaces; decide)
    ![J, c, k - 1] ![0, -1, z] ![T, -b, m] ![-1, 0, 1] ?pv ?nv ?pw ?nw 2 ?hs0 1 ?hs1 ?hw ?hv
  case pv =>
    intro j; fin_cases j
    exacts [.inl v0', .inl BA, .inl v2, .inl v3, .inl v4]
  case nv =>
    intro j; fin_cases j
    exacts [.inr ⟨v5.le, q5⟩, .inl (by change N * J + v * c + (k - 1) < 0; linarith), .inl v7, .inl v8, .inr ⟨v9.le, q9⟩]
  case pw =>
    intro j; fin_cases j
    exacts [.inl w0, .inl w1, .inl w6, .inl w5]
  case nw =>
    intro j; fin_cases j
    exacts [.inr ⟨w4.le, d4⟩, .inr ⟨w2.le, d2⟩, .inl w7, .inl w9]
  case hs0 =>
    rw [(tABCDE a0.ne' _).2.2.1]
    refine (div_pos ?_ a0).ne'
    change 0 < m * J - (k - 1)
    linarith [mul_pos C.m0 C.J0, C.k1]
  case hs1 =>
    rw [(tAPCQ a0.ne' _).2.1]
    refine (div_neg_of_neg_of_pos ?_ a0).ne
    change -b * T + (a - 1 - m) * (-b) - b * m < 0
    linarith [mul_pos b0 (show 0 < a - 1 + T by linarith [C.a1])]
  case hw =>
    intro j
    rw [(tABCDE a0.ne' _).2.2.1]
    refine mul_nonneg (div_nonneg ?_ a0.le) ?_
    · change 0 ≤ m * J - (k - 1)
      linarith [mul_pos C.m0 C.J0, C.k1]
    obtain ⟨e0, e1, e2, e3, e4⟩ := tABCDE (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![T, -b, m]
    fin_cases j
    · exact le_of_le_of_eq (div_nonneg A1.le a0.le) e0.symm
    · refine le_of_le_of_eq (div_nonneg (mul_nonneg C.w0.le (sub_nonneg.2 T1.le)) a0.le) (Eq.trans ?_ e1.symm)
      congr 1; change _ = (b * f - d * m) * T + (f - i * m) * (-b) - (i * b - d) * m; ring
    · refine le_of_le_of_eq (div_nonneg (mul_nonneg C.m0.le (sub_nonneg.2 T1.le)) a0.le) (Eq.trans ?_ e2.symm)
      congr 1; change _ = m * T - m; ring
    · exact le_of_le_of_eq (show (0 : ℝ) ≤ k * T - J * m by linarith) e3.symm
    · refine le_of_le_of_eq (show (0 : ℝ) ≤ (1 - (i - d + F * f)) * (k * T - m * J) from
        mul_nonneg (by linarith [C.B1]) al.le) (Eq.trans ?_ e4.symm)
      change _ = Hy.EAB i d f J c k T (-b) m
      unfold Hy.EAB
      have hh : F * k = 1 - J - c := C.hF
      rw [hT]; grobner
  case hv =>
    intro j
    rw [(tAPCQ a0.ne' _).2.1]
    have neg : (-b * ![T, -b, m] 0 + (a - 1 - m) * ![T, -b, m] 1 - b * ![T, -b, m] 2) / a < 0 := by
      refine div_neg_of_neg_of_pos ?_ a0
      change -b * T + (a - 1 - m) * (-b) - b * m < 0
      linarith [mul_pos b0 (show 0 < a - 1 + T by linarith [C.a1])]
    obtain ⟨e0, e1, e2, e3⟩ := tAPCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![J, c, k - 1]
    obtain ⟨g0, g1, g2, g3⟩ := tAPCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![0, -1, z]
    have P : 0 ≤ Tn a b m i d f J c k APCQ j ![J, c, k - 1] ∧ (Tn a b m i d f J c k APCQ j ![J, c, k - 1] = 0 → 0 ≤ Tn a b m i d f J c k APCQ j ![0, -1, z]) := by
      have del : (-(c * m + b * k) * J + (-m + J * m - k + a * k) * c + (-b + J * b + c - a * c) * (k - 1)) / a
          = (c * (a - 1 - m) - b * (J + k - 1)) / a := by congr 1; ring
      have del' : (-b * J + (a - 1 - m) * c - b * (k - 1)) / a = (c * (a - 1 - m) - b * (J + k - 1)) / a := by congr 1; ring
      have dp := div_pos C.del a0
      fin_cases j
      · have h : 0 < Tn a b m i d f J c k APCQ 0 ![J, c, k - 1] := lt_of_lt_of_eq dp (e0.trans del).symm
        exact ⟨h.le, fun q => absurd q h.ne'⟩
      · have h : 0 < Tn a b m i d f J c k APCQ 1 ![J, c, k - 1] := lt_of_lt_of_eq dp (e1.trans del').symm
        exact ⟨h.le, fun q => absurd q h.ne'⟩
      · refine ⟨le_of_eq (Eq.symm (e2.trans ?_)), fun _ => le_of_le_of_eq (div_nonneg ?_ a0.le) g2.symm⟩
        · rw [div_eq_zero_iff]; left
          change (b * k + c * m - b - a * c) * J + (k - 1 + a * J - J * m) * c - (c + J * b) * (k - 1) = 0
          ring
        · change 0 ≤ (b * k + c * m - b - a * c) * 0 + (k - 1 + a * J - J * m) * (-1) - (c + J * b) * z
          linarith
      · refine ⟨le_of_eq (Eq.symm (e3.trans ?_)), fun _ => le_of_le_of_eq ?_ g3.symm⟩
        · change (J + k - 1) * c - c * (J + (k - 1)) = 0; ring
        · change 0 ≤ (J + k - 1) * (-1) - c * (0 + z)
          linarith
    rcases P.1.lt_or_eq with h | h
    · exact .inl (mul_neg_of_neg_of_pos neg h)
    · exact .inr ⟨by rw [← h, mul_zero], mul_nonpos_of_nonpos_of_nonneg neg.le (P.2 h.symm)⟩

private theorem hR' : (1 - i) * R = f - d * s1 := by
  have C := S.C
  have h : (1 - J) * ((1 - i) * R - (f - d * s1)) = 0 := by linear_combination (1 - i) * C.hR + C.es
  linarith [(mul_eq_zero.1 h).resolve_left (sub_pos.2 C.J1).ne']

/-- The values of the faces at `B - Q`. -/
private theorem atB : R * i + s1 * (-d) + (f - 1) = R - 1 ∧ i + u * (-d) + G * (f - 1) = 1 - G ∧
    0 < -(m / b) * (-d) - (f - 1) ∧ H * i + s0 * (-d) + (f - 1) = 0 ∧ N * i + v * (-d) + (f - 1) = 0 ∧
    -i - (-d) / b < 0 ∧ -i < 0 ∧ I * i + (-d) + (f - 1) < 0 := by
  have C := S.C
  have b0 := C.b0
  refine ⟨by linear_combination -S.hR', by linear_combination C.F8, ?_, by linear_combination C.e2, ?_, ?_, by linarith [C.i0], ?_⟩
  · have e : -(m / b) * (-d) - (f - 1) = (b * (1 - f) + d * m) / b := by field_simp; ring
    rw [e]
    refine div_pos ?_ b0
    rcases le_or_gt f 1 with h | h
    · linarith [mul_nonneg C.b0.le (sub_nonneg.2 h), mul_pos C.d0 C.m0]
    have e2 : b * (1 - f) + d * m = d * (m - b * s0) + b * i * H := by linear_combination (-b) * C.e2
    rw [e2]
    have h1 := mul_lt_mul_of_pos_left (show -H < m - b * s0 by linarith [C.S0]) C.d0
    have h2 := mul_le_mul_of_nonneg_right C.di.le C.H0.le
    linarith
  · have h : b * (N * i + v * (-d) + (f - 1)) = 0 := by linear_combination (-d) * C.hv + C.hN
    exact (mul_eq_zero.1 h).resolve_left b0.ne'
  · have e : -i - (-d) / b = -(i * b - d) / b := by field_simp; ring
    rw [e]; exact div_neg_of_neg_of_pos (neg_neg_of_pos C.e0) b0
  · have := mul_nonpos_of_nonpos_of_nonneg C.I0 C.i0.le
    linarith [C.fd, C.i0]

private theorem vneg (f1 : f < 1) : v < 0 := by
  have C := S.C
  have am : m < a := by
    rcases C.am.lt_or_eq with h | h
    · exact h
    have := mul_pos C.b0 (sub_pos.2 f1)
    have Nn := C.Nn
    rw [h, sub_self, mul_zero] at Nn
    linarith
  have h : v * b < 0 := by rw [C.hv]; linarith [C.N0]
  by_contra hc
  exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 hc) C.b0.le))

/-- **N2.** -/
private theorem leafN2 (f1 : f < 1) (Z : 0 < i - d + F * (f - 1)) (qU : (-I) * (-u) < 1)
    (ye : 0 < ((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k)) : Goal x := by
  have C := S.C
  have a0 := C.a0
  have b0 := C.b0
  obtain ⟨z0, z1, z2, z5, z6, z7, z8, z9⟩ := S.atB
  obtain ⟨o, ho⟩ : ∃ o, o = -u := ⟨_, rfl⟩
  have o0 : 0 < o := by rw [ho]; linarith [C.u0]
  have ue : u = -o := by linarith
  rw [← ho] at ye qU
  have R0 : 0 < R := by linarith [C.R2]
  -- the faces at `w`
  have w0 : 0 < R * o + s1 * 1 + 0 := by linarith [mul_pos R0 o0, C.s10]
  have w1 : o + u * 1 + G * 0 = 0 := by rw [ue]; ring
  have w2 : -(m / b) * 1 - 0 < 0 := by
    have := div_pos C.m0 b0
    linarith
  have w3 : -(0 : ℝ) = 0 := neg_zero
  have w4 : 0 < o + 1 + F * 0 := by linarith
  have w5 : 0 < H * o + s0 * 1 + 0 := by linarith [mul_pos C.H0 o0, C.s00]
  have w6 : N * o + v * 1 + 0 < 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg C.N0 o0.le
    linarith [S.vneg f1]
  have w7 : -o - 1 / b < 0 := by
    have := div_pos one_pos b0
    linarith
  have w8 : -o < 0 := by linarith
  have w9 : 0 < I * o + 1 + 0 := by linarith
  have d1 : (-1 : ℝ) + u * 0 + G * 1 < 0 := by linarith [C.G0]
  have d3 : -(1 : ℝ) < 0 := by norm_num
  have d5 : H * 0 + s0 * 0 + (-1) < 0 := by simp
  have d6 : N * 0 + v * 0 + (-1) < 0 := by simp
  have v3 : 0 < -(f - 1) := by linarith
  have v0' : 0 < R * i + s1 * (-d) + (f - 1) := by rw [z0]; linarith [C.R2]
  have v1' : 0 < i + u * (-d) + G * (f - 1) := by rw [z1]; linarith [C.G0]
  refine cl S ABCDE BPEQ injABCDE injBPEQ ![0, 1, 2, 3, 4] ![5, 6, 7, 8, 9] ![0, 4, 9, 5] ![1, 3, 8, 6]
    (by unfold ABCDE ringFaces; decide) (by unfold BPEQ ringFaces; decide)
    ![i, -d, f - 1] ![0, 0, -1] ![o, 1, 0] ![-1, 0, 1] ?pv ?nv ?pw ?nw 2 ?hs0 0 ?hs1 ?hw ?hv
  case pv =>
    intro j; fin_cases j
    exacts [.inl v0', .inl v1', .inl z2, .inl v3, .inl Z]
  case nv =>
    intro j; fin_cases j
    exacts [.inr ⟨z5.le, d5⟩, .inr ⟨z6.le, d6⟩, .inl z7, .inl z8, .inl z9]
  case pw =>
    intro j; fin_cases j
    exacts [.inl w0, .inl w4, .inl w9, .inl w5]
  case nw =>
    intro j; fin_cases j
    exacts [.inr ⟨w1.le, d1⟩, .inr ⟨w3.le, d3⟩, .inl w8, .inl w6]
  case hs0 =>
    rw [(tABCDE a0.ne' _).2.2.1]
    refine (div_pos ?_ a0).ne'
    change 0 < m * i - (f - 1)
    linarith [mul_pos C.m0 C.i0]
  case hs1 =>
    rw [(tBPEQ _).1]
    refine (show (0 : ℝ) < _ from ?_).ne'
    change 0 < f * (o + 1) + (1 + d - i) * 0
    linarith [mul_pos C.f0 (show 0 < o + 1 by linarith)]
  case hw =>
    intro j
    rw [(tABCDE a0.ne' _).2.2.1]
    refine mul_nonneg (div_nonneg ?_ a0.le) ?_
    · change 0 ≤ m * i - (f - 1)
      linarith [mul_pos C.m0 C.i0]
    obtain ⟨e0, e1, e2, e3, e4⟩ := tABCDE (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![o, 1, 0]
    have wU : (b * f - d * m) * o = f * (a - 1) - (1 - i) * m := by
      have h : d * ((b * f - d * m) * o - (f * (a - 1) - (1 - i) * m)) = 0 := by
        rw [ho]; linear_combination (b * f - d * m) * C.F8 - f * C.hG
      linarith [(mul_eq_zero.1 h).resolve_left C.d0.ne']
    fin_cases j
    · refine le_of_le_of_eq (div_nonneg ?_ a0.le) e0.symm
      change 0 ≤ Hy.ABC a b m i d f J c k o 1 0
      have key : (b * f - d * m) * Hy.ABC a b m i d f J c k o 1 0 = (a * f - m) *
          (Hy.X a b m d f c k * (1 - i) - Hy.th a m i f J k * d + Hy.zz a b i d J c * (-f)) := by
        have e : (b * f - d * m) * Hy.ABC a b m i d f J c k o 1 0
            = Hy.X a b m d f c k * ((b * f - d * m) * o) - Hy.th a m i f J k * (b * f - d * m) := by unfold Hy.ABC; ring
        rw [e, wU]; unfold Hy.X Hy.th Hy.zz; ring
      have p : 0 ≤ (b * f - d * m) * Hy.ABC a b m i d f J c k o 1 0 := by
        rw [key]; exact mul_nonneg (sub_nonneg.2 C.afm) C.PB.le
      exact nonneg_of_mul_nonneg_right p C.w0
    · refine le_of_le_of_eq (div_nonneg (sub_nonneg.2 C.afm) a0.le) (Eq.trans ?_ e1.symm)
      congr 1; change _ = (b * f - d * m) * o + (f - i * m) * 1 - (i * b - d) * 0
      linear_combination -wU
    · refine le_of_le_of_eq (div_nonneg (mul_nonneg C.m0.le o0.le) a0.le) (Eq.trans ?_ e2.symm)
      congr 1; change _ = m * o - 0; ring
    · refine le_of_le_of_eq (mul_nonneg C.k0.le o0.le) (Eq.trans ?_ e3.symm)
      change _ = k * o - J * 0; ring
    · refine le_of_le_of_eq ye.le (Eq.trans ?_ e4.symm)
      change _ = Hy.EAB i d f J c k o 1 0
      unfold Hy.EAB; ring
  case hv =>
    intro j
    rw [(tBPEQ _).1]
    have pos : 0 < f * (![o, 1, 0] 0 + ![o, 1, 0] 1) + (1 + d - i) * ![o, 1, 0] 2 := by
      change 0 < f * (o + 1) + (1 + d - i) * 0
      linarith [mul_pos C.f0 (show 0 < o + 1 by linarith)]
    obtain ⟨e0, e1, e2, e3⟩ := tBPEQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) ![i, -d, f - 1]
    obtain ⟨g0, g1, g2, g3⟩ := tBPEQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) ![0, 0, -1]
    have neg : f + i - 1 - d < 0 := by linarith [C.fd, C.i1]
    fin_cases j
    · refine .inl (mul_neg_of_pos_of_neg pos (lt_of_eq_of_lt (e0.trans ?_) neg))
      change f * (i + -d) + (1 + d - i) * (f - 1) = _; ring
    · refine .inl (mul_neg_of_pos_of_neg pos (lt_of_eq_of_lt (e1.trans ?_) neg))
      change i + -d + (f - 1) = _; ring
    · have z : Tn a b m i d f J c k BPEQ 2 ![i, -d, f - 1] = 0 := by
        rw [e2]; change (1 + d - f) * i + i * (-d + (f - 1)) = 0; ring
      refine .inr ⟨le_of_eq (by change _ * Tn a b m i d f J c k BPEQ 2 _ = 0; rw [z, mul_zero]), mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_eq_of_le g2 ?_)⟩
      change (1 + d - f) * 0 + i * (0 + -1) ≤ 0
      linarith [C.i0]
    · have z : Tn a b m i d f J c k BPEQ 3 ![i, -d, f - 1] = 0 := by
        rw [e3]; change d * (i + (f - 1)) + (f + i - 1) * (-d) = 0; ring
      refine .inr ⟨le_of_eq (by change _ * Tn a b m i d f J c k BPEQ 3 _ = 0; rw [z, mul_zero]), mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_eq_of_le g3 ?_)⟩
      change d * (0 + -1) + (f + i - 1) * 0 ≤ 0
      linarith [C.d0]

/-- **O.** -/
private theorem leafO (f1 : f < 1) (Z : 0 < i - d + F * (f - 1)) (qU : 1 ≤ (-I) * (-u)) : Goal x := by
  have C := S.C
  have a0 := C.a0
  have b0 := C.b0
  obtain ⟨z0, z1, z2, z5, z6, z7, z8, z9⟩ := S.atB
  have I0 : I < 0 := by
    rcases C.I0.lt_or_eq with h | h
    · exact h
    rw [h, neg_zero, zero_mul] at qU; linarith
  have v3 : 0 < -(f - 1) := by linarith
  have R0 : 0 < R := by linarith [C.R2]
  have v' := S.vneg f1
  have w0 : 0 < R * 1 + s1 * (-I) + 0 := by linarith [mul_pos C.s10 (neg_pos.2 I0)]
  have w1 : 1 + u * (-I) + G * 0 ≤ 0 := by
    have e : 1 + u * (-I) + G * 0 = 1 - (-I) * (-u) := by ring
    rw [e]; linarith
  have w3 : -(0 : ℝ) = 0 := neg_zero
  have w4 : 0 < 1 + -I + F * 0 := by linarith
  have w5 : 0 < H * 1 + s0 * (-I) + 0 := by linarith [mul_pos C.s00 (neg_pos.2 I0), C.H0]
  have w6 : N * 1 + v * (-I) + 0 < 0 := by
    have := mul_neg_of_neg_of_pos v' (neg_pos.2 I0)
    linarith [C.N0]
  have w8 : -(1 : ℝ) < 0 := by norm_num
  have w9 : I * 1 + -I + 0 = 0 := by ring
  have d1 : (-1 : ℝ) + u * 2 + G * 1 < 0 := by linarith [C.G0, C.u0]
  have d3 : -(1 : ℝ) < 0 := by norm_num
  have d9 : 0 < I * (-1) + 2 + 1 := by linarith
  have q5 : 0 < H * (-1) + s0 * 0 + 1 := by linarith [C.H1]
  have q6 : 0 < N * (-1) + v * 0 + 1 := by linarith [C.N0]
  refine cl S AEDCQ BPEQ injAEDCQ injBPEQ ![4, 3, 2, 6, 5] ![9, 8, 7, 7, 9] ![0, 4, 9, 5] ![1, 3, 8, 6]
    (by unfold AEDCQ ringFaces; decide) (by unfold BPEQ ringFaces; decide)
    ![i, -d, f - 1] ![-1, 0, 1] ![1, -I, 0] ![-1, 2, 1] ?pv ?nv ?pw ?nw 0 ?hs0 0 ?hs1 ?hw ?hv
  case pv =>
    intro j; fin_cases j
    exacts [.inl Z, .inl v3, .inl z2, .inr ⟨z6.ge, q6⟩, .inr ⟨z5.ge, q5⟩]
  case nv =>
    intro j; fin_cases j
    exacts [.inl z9, .inl z8, .inl z7, .inl z7, .inl z9]
  case pw =>
    intro j; fin_cases j
    exacts [.inl w0, .inl w4, .inr ⟨w9.ge, d9⟩, .inl w5]
  case nw =>
    intro j; fin_cases j
    exacts [.inr ⟨w1, d1⟩, .inr ⟨w3.le, d3⟩, .inl w8, .inl w6]
  case hs0 =>
    rw [(tAEDCQ a0.ne' _).1]
    refine (show _ < (0 : ℝ) from ?_).ne
    change J * (f - 1) - k * i < 0
    linarith [mul_pos C.J0 (sub_pos.2 f1), mul_pos C.k0 C.i0]
  case hs1 =>
    rw [(tBPEQ _).1]
    refine (show (0 : ℝ) < _ from ?_).ne'
    change 0 < f * (1 + -I) + (1 + d - i) * 0
    linarith [mul_pos C.f0 (show 0 < 1 + -I by linarith)]
  case hw =>
    intro j
    rw [(tAEDCQ a0.ne' _).1]
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · change J * (f - 1) - k * i ≤ 0
      linarith [mul_pos C.J0 (sub_pos.2 f1), mul_pos C.k0 C.i0]
    obtain ⟨e0, e1, e2, e3, e4⟩ := tAEDCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![1, -I, 0]
    fin_cases j
    · refine le_of_eq_of_le (e0.trans ?_) (neg_nonpos.2 C.k0.le)
      change J * 0 - k * 1 = _; ring
    · refine le_of_eq_of_le e1 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change 0 - m * 1 ≤ 0
      linarith [C.m0]
    · refine le_of_eq_of_le e2 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change -(b * 1 + -I) ≤ 0
      linarith
    · refine le_of_eq_of_le e3 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change (b * k + c * m - b - a * c) * 1 + (k - 1 + a * J - J * m) * (-I) - (c + J * b) * 0 ≤ 0
      have e : (b * k + c * m - b - a * c) * 1 + (k - 1 + a * J - J * m) * (-I) - (c + J * b) * 0
          = -((1 - k) * (b - I + a - m)) := by linear_combination (m - a) * C.hI
      rw [e, neg_nonpos]
      exact mul_nonneg (sub_nonneg.2 C.k1.le) (by linarith [C.am])
    · refine le_of_eq (e4.trans ?_)
      change (1 - c - k) * 1 + J * (-I + 0) = 0
      linear_combination -C.hI
  case hv =>
    intro j
    rw [(tBPEQ _).1]
    have pos : 0 < f * (![1, -I, 0] 0 + ![1, -I, 0] 1) + (1 + d - i) * ![1, -I, 0] 2 := by
      change 0 < f * (1 + -I) + (1 + d - i) * 0
      linarith [mul_pos C.f0 (show 0 < 1 + -I by linarith)]
    obtain ⟨e0, e1, e2, e3⟩ := tBPEQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) ![i, -d, f - 1]
    obtain ⟨g0, g1, g2, g3⟩ := tBPEQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) ![-1, 0, 1]
    have neg : f + i - 1 - d < 0 := by linarith [C.fd, C.i1]
    fin_cases j
    · refine .inl (mul_neg_of_pos_of_neg pos (lt_of_eq_of_lt (e0.trans ?_) neg))
      change f * (i + -d) + (1 + d - i) * (f - 1) = _; ring
    · refine .inl (mul_neg_of_pos_of_neg pos (lt_of_eq_of_lt (e1.trans ?_) neg))
      change i + -d + (f - 1) = _; ring
    · have z : Tn a b m i d f J c k BPEQ 2 ![i, -d, f - 1] = 0 := by
        rw [e2]; change (1 + d - f) * i + i * (-d + (f - 1)) = 0; ring
      refine .inr ⟨le_of_eq (by change _ * Tn a b m i d f J c k BPEQ 2 _ = 0; rw [z, mul_zero]), mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_eq_of_le g2 ?_)⟩
      change (1 + d - f) * (-1) + i * (0 + 1) ≤ 0
      linarith
    · have z : Tn a b m i d f J c k BPEQ 3 ![i, -d, f - 1] = 0 := by
        rw [e3]; change d * (i + (f - 1)) + (f + i - 1) * (-d) = 0; ring
      refine .inr ⟨le_of_eq (by change _ * Tn a b m i d f J c k BPEQ 3 _ = 0; rw [z, mul_zero]), mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_eq_of_le g3 ?_)⟩
      change d * (-1 + 1) + (f + i - 1) * 0 ≤ 0
      linarith

/-- **P'.** -/
private theorem leafP (T2 : 0 ≤ (f - 1) * (a * c + b * (1 - J) - c) + d * k * (a - 1) + b * i * k + c * i * m - d * m * (1 - J))
    (W : 0 < (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a) : Goal x := by
  have C := S.C
  have a0 := C.a0
  have b0 := C.b0
  have R0 : 0 < R := by linarith [C.R2]
  have mbI : m < b - I := by linarith [C.Ib]
  -- the third coordinate of `w`
  obtain ⟨z, zm, zb, z1, zc⟩ : ∃ z : ℝ, m < z ∧ z ≤ b - I ∧ 0 ≤ a + G * (z - m) ∧ (z = b - I ∨ (G < 0 ∧ G * (z - m) = -a)) := by
    rcases le_or_gt 0 (a + G * (b - I - m)) with h | h
    · exact ⟨b - I, mbI, le_rfl, h, .inl rfl⟩
    have G0 : G < 0 := by
      rcases C.G0.lt_or_eq with q | q
      · exact q
      rw [q, zero_mul, add_zero] at h; linarith
    have e : G * (m - a / G - m) = -a := by
      have := G0.ne
      field_simp; ring
    have p : 0 < -(a / G) := neg_pos.2 (div_neg_of_pos_of_neg a0 G0)
    refine ⟨m - a / G, by linarith, ?_, by rw [e]; linarith, .inr ⟨G0, e⟩⟩
    by_contra q
    have := mul_le_mul_of_nonpos_left (show b - I - m ≤ m - a / G - m by linarith) G0.le
    linarith
  have z0 : 0 < z := C.m0.trans zm
  -- the faces at `w`
  have w0 : 0 < R * 1 + s1 * (-b) + z := by
    have : s1 * b < m := by linarith [C.mb]
    linarith
  have w1 : 0 ≤ 1 + u * (-b) + G * z := by
    have e : 1 + u * (-b) + G * z = a + G * (z - m) := by linear_combination -C.hu
    rw [e]; exact z1
  have w2 : -(m / b) * (-b) - z < 0 := by
    have e : -(m / b) * (-b) = m := by field_simp
    rw [e]; linarith
  have w4 : 1 + (-b) + F * z < 0 := by
    have at_m : 1 - b + F * m < 0 := by linarith [C.T1]
    have at_b : 1 - b + F * (b - I) < 0 := by
      have e : k * (1 - b + F * (b - I)) = (1 - I) * (k - J * (b - I)) := by
        linear_combination (b - I) * C.hF + (I - b) * C.hI
      have p : k < J * (b - I) := lt_trans C.km (mul_lt_mul_of_pos_left mbI C.J0)
      have h : k * (1 - b + F * (b - I)) < 0 := by
        rw [e]; exact mul_neg_of_pos_of_neg (by linarith [C.I0]) (by linarith)
      exact neg_of_mul_neg_right h C.k0.le
    rcases le_total 0 F with q | q
    · have := mul_le_mul_of_nonneg_left zb q
      linarith
    · have := mul_le_mul_of_nonpos_left zm.le q
      linarith
  have w5 : 0 < H * 1 + s0 * (-b) + z := by linarith [C.S0]
  have w6 : 0 < N * 1 + v * (-b) + z := by
    have e : N * 1 + v * (-b) + z = a - m + z := by linear_combination -C.hv
    rw [e]; linarith [C.am]
  have w7 : -(1 : ℝ) - (-b) / b = 0 := by field_simp; ring
  have w8 : -(1 : ℝ) < 0 := by norm_num
  have w9 : I * 1 + (-b) + z ≤ 0 := by linarith
  have G1 : 0 < 1 + u * 0 + G * (-1) := by linarith [C.G0]
  have D7 : -(1 : ℝ) - 0 / b < 0 := by simp
  have D9 : I * 1 + 0 + (-1) < 0 := by linarith [C.I0]
  -- the view `B - Q + t (p - H A)`
  obtain ⟨t, t0, tf, tZ, tp⟩ : ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ 1 - f + t * (H * k) ∧ 0 ≤ i - d + F * (f - 1) + t * (1 - H) ∧
      (0 < t → 1 < f ∨ i - d + F * (f - 1) < 0) := by
    have Hk : 0 < H * k := mul_pos C.H0 C.k0
    have H1 : 0 < 1 - H := sub_pos.2 C.H1
    obtain ⟨p, hp⟩ : ∃ p, p = (f - 1) / (H * k) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = -(i - d + F * (f - 1)) / (1 - H) := ⟨_, rfl⟩
    have ep : p * (H * k) = f - 1 := by rw [hp]; exact div_mul_cancel₀ _ Hk.ne'
    have eq : q * (1 - H) = -(i - d + F * (f - 1)) := by rw [hq]; exact div_mul_cancel₀ _ H1.ne'
    refine ⟨max 0 (max p q), le_max_left _ _, ?_, ?_, fun h => ?_⟩
    · have := mul_le_mul_of_nonneg_right (le_trans (le_max_left p q) (le_max_right 0 _)) Hk.le
      linarith
    · have := mul_le_mul_of_nonneg_right (le_trans (le_max_right p q) (le_max_right 0 _)) H1.le
      linarith
    · rcases lt_max_iff.1 h with h | h
      · exact absurd h (lt_irrefl 0)
      rcases lt_max_iff.1 h with h | h
      · have := mul_pos h Hk
        exact .inl (by linarith)
      · have := mul_pos h H1
        exact .inr (by linarith)
  obtain ⟨b0', b1, b2, b5, b6, b7, b8, b9⟩ := S.atB
  obtain ⟨v0, hv0⟩ : ∃ q, q = i + t * (1 - H * J) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ q, q = -d - t * (H * c) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ q, q = f - 1 - t * (H * k) := ⟨_, rfl⟩
  have HJ : 0 < 1 - H * J := by
    have := mul_lt_mul_of_pos_right C.H1 C.J0
    linarith [C.J1]
  have p0 : 0 ≤ R * v0 + s1 * v1 + v2 := by
    have e : R * v0 + s1 * v1 + v2 = (R - 1) + t * (R * (1 - H)) := by
      have hr : R * J + s1 * c + k = R := by linear_combination -C.hR
      rw [hv0, hv1, hv2]; linear_combination b0' - t * H * hr
    rw [e]
    exact add_nonneg (by linarith [C.R2]) (mul_nonneg t0 (mul_nonneg R0.le (sub_nonneg.2 C.H1.le)))
  have p1 : 0 ≤ v0 + u * v1 + G * v2 := by
    have e : v0 + u * v1 + G * v2 = (1 - G) + t * (1 - H * (J + u * c + G * k)) := by
      rw [hv0, hv1, hv2]; linear_combination b1
    rw [e]
    have h : J + u * c + G * k ≤ J := by
      have := mul_nonpos_of_nonpos_of_nonneg C.u0.le C.c0.le
      have := mul_nonpos_of_nonpos_of_nonneg C.G0 C.k0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h C.H0.le
    exact add_nonneg (by linarith [C.G0]) (mul_nonneg t0 (by linarith))
  have p2 : 0 ≤ -(m / b) * v1 - v2 := by
    have e : -(m / b) * v1 - v2 = (-(m / b) * (-d) - (f - 1)) + t * (H * (k + m * c / b)) := by
      rw [hv1, hv2]; ring
    rw [e]
    exact add_nonneg b2.le (mul_nonneg t0 (mul_nonneg C.H0.le (add_nonneg C.k0.le (div_nonneg (mul_nonneg C.m0.le C.c0.le) b0.le))))
  have p3 : 0 ≤ -v2 := by rw [hv2]; linarith
  have p4 : 0 ≤ v0 + v1 + F * v2 := by
    have e : v0 + v1 + F * v2 = i - d + F * (f - 1) + t * (1 - H) := by
      have h : J + c + F * k = 1 := by linear_combination C.hF
      rw [hv0, hv1, hv2]; linear_combination (-t * H) * h
    rw [e]; exact tZ
  have p5 : H * v0 + s0 * v1 + v2 = 0 := by
    rw [hv0, hv1, hv2]; linear_combination C.e2 - t * H * C.e1
  have p6 : N * v0 + v * v1 + v2 ≤ 0 := by
    have e : N * v0 + v * v1 + v2 = t * (N - H * (N * J + v * c + k)) := by
      rw [hv0, hv1, hv2]; linear_combination b6
    rcases t0.lt_or_eq with q | q
    swap
    · rw [e, ← q, zero_mul]
    have dH := C.C8 (tp q)
    have ed : d * (N - H * (N * J + v * c + k)) = (N - H) * (d - H * (J * d + i * c)) := by
      linear_combination (H * c) * b6 + (-(H * d)) * C.e1 + (-(H * c)) * C.e2
    have h : d * (N - H * (N * J + v * c + k)) ≤ 0 := by
      rw [ed]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [C.N0, C.H0]) (sub_nonneg.2 dH)
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos t0 ?_
    by_contra hc
    exact absurd h (not_le.2 (mul_pos C.d0 (not_le.1 hc)))
  have p7 : -v0 - v1 / b ≤ 0 := by
    have e : -v0 - v1 / b = (-i - (-d) / b) - t * (b * (1 - H * J) - H * c) / b := by
      rw [hv0, hv1]; field_simp; ring
    rw [e]
    have h : 0 ≤ b * (1 - H * J) - H * c := by
      have h1 : k + J * H < b * J * s0 := by
        have := C.SS
        linarith [C.e1]
      have h2 : J * H < J * (b * s0) := by linarith [C.k0]
      have h3 := lt_of_mul_lt_mul_left h2 C.J0.le
      have h4 := mul_lt_mul_of_pos_left h3 C.c0
      have e2 : b * (1 - H * J) - H * c = c * (b * s0) - c * H + b * k := by linear_combination (-b) * C.e1
      rw [e2]; linarith [mul_pos b0 C.k0]
    have := div_nonneg (mul_nonneg t0 h) b0.le
    linarith
  have p8 : -v0 < 0 := by
    rw [hv0]; linarith [mul_nonneg t0 HJ.le, C.i0]
  have p9 : I * v0 + v1 + v2 < 0 := by
    have e : I * v0 + v1 + v2 = (I * i + (-d) + (f - 1)) + t * (I - H) := by
      have h : I * J + c + k = 1 := by linear_combination C.hI
      rw [hv0, hv1, hv2]; linear_combination (-t * H) * h
    rw [e]
    have := mul_nonpos_of_nonneg_of_nonpos t0 (show I - H ≤ 0 by linarith [C.I0, C.H0])
    linarith
  have s0d : 0 < R * 1 + s1 * 0 + (-1) := by linarith [C.R2]
  have s2d : 0 < -(m / b) * 0 - (-1) := by simp
  have s3d : 0 < -(-1 : ℝ) := by norm_num
  have s4d : 0 < 1 + 0 + F * (-1) := by linarith [C.F1]
  have s5d : H * 1 + s0 * 0 + (-1) < 0 := by linarith [C.H1]
  have s6d : N * 1 + v * 0 + (-1) < 0 := by linarith [C.N0]
  refine cl S APCQ ABCDE injAPCQ injABCDE ![0, 1, 6, 5] ![4, 2, 7, 9] ![0, 1, 2, 3, 4] ![5, 6, 7, 8, 9]
    (by unfold APCQ ringFaces; decide) (by unfold ABCDE ringFaces; decide)
    ![1, -b, z] ![1, 0, -1] ![v0, v1, v2] ![1, 0, -1] ?pv ?nv ?pw ?nw 1 ?hs0 2 ?hs1 ?hw ?hv
  case pv =>
    intro j; fin_cases j
    exacts [.inl w0, .inr ⟨w1, G1⟩, .inl w6, .inl w5]
  case nv =>
    intro j; fin_cases j
    exacts [.inl w4, .inl w2, .inr ⟨w7.le, D7⟩, .inr ⟨w9, D9⟩]
  case pw =>
    intro j; fin_cases j
    exacts [.inr ⟨p0, s0d⟩, .inr ⟨p1, G1⟩, .inr ⟨p2, s2d⟩, .inr ⟨p3, s3d⟩, .inr ⟨p4, s4d⟩]
  case nw =>
    intro j; fin_cases j
    exacts [.inr ⟨p5.le, s5d⟩, .inr ⟨p6, s6d⟩, .inr ⟨p7, D7⟩, .inl p8, .inl p9]
  case hs0 =>
    rw [(tAPCQ a0.ne' _).2.1]
    refine (div_neg_of_neg_of_pos ?_ a0).ne
    change -b * 1 + (a - 1 - m) * (-b) - b * z < 0
    linarith [mul_pos b0 (show 0 < a - m + z by linarith [C.am])]
  case hs1 =>
    rw [(tABCDE a0.ne' _).2.2.1]
    refine (div_pos ?_ a0).ne'
    change 0 < m * v0 - v2
    have h1 : 0 ≤ m * (t * (1 - H * J)) := mul_nonneg C.m0.le (mul_nonneg t0 HJ.le)
    have h2 := mul_pos C.m0 C.i0
    rw [hv0, hv2]; linarith
  case hw =>
    intro j
    rw [(tAPCQ a0.ne' _).2.1]
    refine mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ a0.le) ?_
    · change -b * 1 + (a - 1 - m) * (-b) - b * z ≤ 0
      linarith [mul_pos b0 (show 0 < a - m + z by linarith [C.am])]
    obtain ⟨e0, e1, e2, e3⟩ := tAPCQ (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![v0, v1, v2]
    have tH : 0 ≤ t * (1 - H) := mul_nonneg t0 (sub_nonneg.2 C.H1.le)
    have tH' : 0 ≤ t * H := mul_nonneg t0 C.H0.le
    have dp := C.del.le
    have F4 := C.F4.le
    fin_cases j
    · refine le_of_eq_of_le e0 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change -(c * m + b * k) * v0 + (-m + J * m - k + a * k) * v1 + (-b + J * b + c - a * c) * v2 ≤ 0
      have e : -(c * m + b * k) * v0 + (-m + J * m - k + a * k) * v1 + (-b + J * b + c - a * c) * v2
          = -((f - 1) * (a * c + b * (1 - J) - c) + d * k * (a - 1) + b * i * k + c * i * m - d * m * (1 - J))
            - t * (1 - H) * (c * m + b * k) := by rw [hv0, hv1, hv2]; ring
      rw [e]
      have := mul_nonneg tH (add_nonneg (mul_nonneg C.c0.le C.m0.le) (mul_nonneg b0.le C.k0.le))
      linarith
    · refine le_of_eq_of_le e1 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change -b * v0 + (a - 1 - m) * v1 - b * v2 ≤ 0
      have e : -b * v0 + (a - 1 - m) * v1 - b * v2
          = -(d * (a - 1 - m) + b * (f - (1 - i))) - t * (1 - H) * b - t * H * (c * (a - 1 - m) - b * (J + k - 1)) := by
        rw [hv0, hv1, hv2]; ring
      rw [e]
      have h0 : 0 ≤ d * (a - 1 - m) + b * (f - (1 - i)) := by
        have h : 0 ≤ c * (d * (a - 1 - m) + b * (f - (1 - i))) := by
          have h1 := mul_nonneg C.d0.le dp
          have h2 := mul_nonneg b0.le F4
          have e2 : c * (d * (a - 1 - m) + b * (f - (1 - i)))
              = d * (c * (a - 1 - m) - b * (J + k - 1)) + b * (c * (f - (1 - i)) - d * ((1 - k) - J)) := by ring
          rw [e2]; linarith
        exact nonneg_of_mul_nonneg_right h C.c0
      have h1 := mul_nonneg tH b0.le
      have h2 := mul_nonneg tH' dp
      linarith
    · refine le_of_eq_of_le e2 (div_nonpos_of_nonpos_of_nonneg ?_ a0.le)
      change (b * k + c * m - b - a * c) * v0 + (k - 1 + a * J - J * m) * v1 - (c + J * b) * v2 ≤ 0
      have e : (b * k + c * m - b - a * c) * v0 + (k - 1 + a * J - J * m) * v1 - (c + J * b) * v2
          = -(J * (d * (a - m) + b * (f - 1)) + c * (i * (a - m) + f - 1) + (1 - k) * (i * b - d))
            - t * (1 - H) * (c * (a - m) + b * (1 - k)) - t * H * (c * (a - 1 - m) - b * (J + k - 1)) := by
        rw [hv0, hv1, hv2]; ring
      rw [e]
      have h1 := mul_nonneg C.J0.le (show 0 ≤ d * (a - m) + b * (f - 1) by linarith [C.Nn])
      have h2 := mul_nonneg C.c0.le C.eV
      have h3 := mul_nonneg (sub_nonneg.2 C.k1.le) C.e0.le
      have h4 := mul_nonneg tH (add_nonneg (mul_nonneg C.c0.le (sub_nonneg.2 C.am)) (mul_nonneg b0.le (sub_nonneg.2 C.k1.le)))
      have h5 := mul_nonneg tH' dp
      linarith
    · refine le_of_eq_of_le e3 ?_
      change (J + k - 1) * v1 - c * (v0 + v2) ≤ 0
      have e : (J + k - 1) * v1 - c * (v0 + v2) = -(c * (f - (1 - i)) - d * ((1 - k) - J)) - t * (1 - H) * c := by
        rw [hv0, hv1, hv2]; ring
      rw [e]
      have := mul_nonneg tH C.c0.le
      linarith
  case hv =>
    intro j
    rw [(tABCDE a0.ne' _).2.2.1]
    have pos : 0 < (m * ![v0, v1, v2] 0 - ![v0, v1, v2] 2) / a := by
      refine div_pos ?_ a0
      change 0 < m * v0 - v2
      have h1 : 0 ≤ m * (t * (1 - H * J)) := mul_nonneg C.m0.le (mul_nonneg t0 HJ.le)
      have h2 := mul_pos C.m0 C.i0
      rw [hv0, hv2]; linarith
    refine .inl (mul_neg_of_pos_of_neg pos ?_)
    obtain ⟨e0, e1, e2, e3, e4⟩ := tABCDE (b := b) (m := m) (i := i) (d := d) (f := f) (J := J) (c := c) (k := k) a0.ne' ![1, -b, z]
    fin_cases j
    · refine lt_of_eq_of_lt e0 (div_neg_of_neg_of_pos ?_ a0)
      change Hy.ABC a b m i d f J c k 1 (-b) z < 0
      rcases zc with h | ⟨G0, h⟩
      · have L : a * (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I)
            = -(Hy.X a b m d f c k + Hy.th a m i f J k * b + Hy.zz a b i d J c * (b - I)) := by
          unfold Hy.X Hy.th Hy.zz
          linear_combination (a * (d - i * b)) * C.hI
        have e : Hy.ABC a b m i d f J c k 1 (-b) z
            = -(a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)) := by
          have e0 : a * ((b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a)
              = a * (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) := by field_simp
          rw [e0, L, h]; unfold Hy.ABC; ring
        rw [e, neg_lt_zero]; exact mul_pos a0 W
      · have Kz : (b * (1 - i) - d * (a - 1)) * (z - m) = -(a * (b * f - d * m)) := by
          linear_combination (b * f - d * m) * h - (z - m) * C.hG
        have key : (b * (1 - i) - d * (a - 1)) * Hy.ABC a b m i d f J c k 1 (-b) z = a * (i * b - d) *
            (Hy.X a b m d f c k * (1 - i) - Hy.th a m i f J k * d + Hy.zz a b i d J c * (-f)) := by
          have e : (b * (1 - i) - d * (a - 1)) * Hy.ABC a b m i d f J c k 1 (-b) z
              = (b * (1 - i) - d * (a - 1)) * (Hy.X a b m d f c k + Hy.th a m i f J k * b + Hy.zz a b i d J c * m)
                + Hy.zz a b i d J c * ((b * (1 - i) - d * (a - 1)) * (z - m)) := by unfold Hy.ABC; ring
          rw [e, Kz]; unfold Hy.X Hy.th Hy.zz; ring
        have K0 : b * (1 - i) - d * (a - 1) < 0 := by rw [← C.hG]; exact mul_neg_of_neg_of_pos G0 C.w0
        have p : 0 < (b * (1 - i) - d * (a - 1)) * Hy.ABC a b m i d f J c k 1 (-b) z := by
          rw [key]; exact mul_pos (mul_pos a0 C.e0) C.PB
        by_contra q
        exact absurd p (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg K0.le (not_lt.1 q)))
    · refine lt_of_eq_of_lt e1 (div_neg_of_neg_of_pos ?_ a0)
      change (b * f - d * m) * 1 + (f - i * m) * (-b) - (i * b - d) * z < 0
      have e : (b * f - d * m) * 1 + (f - i * m) * (-b) - (i * b - d) * z = -((i * b - d) * (z - m)) := by ring
      rw [e, neg_lt_zero]; exact mul_pos C.e0 (sub_pos.2 zm)
    · refine lt_of_eq_of_lt e2 (div_neg_of_neg_of_pos ?_ a0)
      change m * 1 - z < 0
      linarith
    · refine lt_of_eq_of_lt e3 ?_
      change k * 1 - J * z < 0
      have := mul_lt_mul_of_pos_left zm C.J0
      linarith [C.km]
    · refine lt_of_eq_of_lt e4 ?_
      change Hy.EAB i d f J c k 1 (-b) z < 0
      unfold Hy.EAB
      have X' : 0 < J - i + (J * d + i * c) := by
        linarith [C.iJ, mul_pos C.J0 C.d0, mul_pos C.i0 C.c0]
      rcases zc with h | ⟨G0, h⟩
      · have e : ((c - 1) * f + k * (1 + d)) * 1 - (J * f - i * k) * (-b) - (J - i + (J * d + i * c)) * z
            = -((b * J + c - 1) * (1 + d - f + i * (-I))) := by
          rw [h]; linear_combination (1 + d - b * i) * C.hI
        rw [e, neg_lt_zero]
        refine mul_pos ?_ ?_
        · have := mul_lt_mul_of_pos_left C.s0' (add_pos (mul_pos b0 C.J0) C.c0)
          linarith [C.SS]
        · have := mul_nonneg C.i0.le (neg_nonneg.2 C.I0)
          linarith [C.fd]
      · obtain ⟨g, hg⟩ : ∃ g, g = -G := ⟨_, rfl⟩
        have g0 : 0 < g := by rw [hg]; linarith
        have gz : g * z = 1 + b * (-u) := by rw [hg]; linear_combination -h + C.hu
        have dU : d * (-u) = 1 - i + g * f := by rw [hg]; exact C.F8
        have id : d * g * (((c - 1) * f + k * (1 + d)) * 1 - (J * f - i * k) * (-b) - (J - i + (J * d + i * c)) * z)
            = -((J - i + (J * d + i * c)) * d + (J - i + (J * d + i * c)) * b * (1 - i)
              + g * (b * (f * (J - i + i * c) + i * k * d) - d * ((c - 1) * f + k * (1 + d)))) := by
          linear_combination (-(J - i + (J * d + i * c)) * d) * gz - (J - i + (J * d + i * c)) * b * dU
        have Y0 : 0 < f * (J - i + i * c) + i * k * d :=
          add_pos (mul_pos C.f0 (by linarith [C.iJ, mul_pos C.i0 C.c0])) (mul_pos (mul_pos C.i0 C.k0) C.d0)
        have big : 0 ≤ b * (f * (J - i + i * c) + i * k * d) - d * ((c - 1) * f + k * (1 + d)) := by
          have h1 := mul_le_mul_of_nonneg_right C.di.le Y0.le
          have h2 : 0 ≤ i * (b * (f * (J - i + i * c) + i * k * d) - d * ((c - 1) * f + k * (1 + d))) := by
            have h3 := mul_pos C.d0 C.Jfik
            have e2 : i * (b * (f * (J - i + i * c) + i * k * d) - d * ((c - 1) * f + k * (1 + d)))
                = (i * b * (f * (J - i + i * c) + i * k * d) - d * (f * (J - i + i * c) + i * k * d))
                  + d * (J * f - i * k) := by ring
            rw [e2]; linarith
          exact nonneg_of_mul_nonneg_right h2 C.i0
        have neg : d * g * (((c - 1) * f + k * (1 + d)) * 1 - (J * f - i * k) * (-b) - (J - i + (J * d + i * c)) * z) < 0 := by
          rw [id, neg_lt_zero]
          have h1 := mul_pos X' C.d0
          have h2 := mul_pos (mul_pos X' b0) (sub_pos.2 C.i1)
          have h3 := mul_nonneg g0.le big
          linarith
        by_contra q
        exact absurd neg (not_lt.2 (mul_nonneg (mul_nonneg C.d0.le g0.le) (not_lt.1 q)))

/-- The tree. -/
private theorem all : Goal x := by
  have C := S.C
  by_cases h : 0 < J + u * c + G * (k - 1) ∧ 0 < Hy.ABC a b m i d f J c k (b - m * F) (-b) m
  · rcases le_or_gt a ((-N) * (b - m * F - 1)) with n | n
    · exact S.leafC h.1 n
    · exact S.leafN1 h.1 h.2 n
  have W : 0 < (b * J + c) * (1 + d - f + i * (-I)) - (c + d + b * (J - i)) * (a + b - m + -I) / a ∧
      0 < ((c - 1) * f + k * (1 + d)) * (-u) - (J * f - i * k) := by
    rcases le_or_gt (J + u * c + G * (k - 1)) 0 with q | q
    · exact ⟨C.C3 q, C.C4 q⟩
    have A1 : Hy.ABC a b m i d f J c k (b - m * F) (-b) m ≤ 0 := not_lt.1 fun r => h ⟨q, r⟩
    exact ⟨C.C2 A1, C.C5 A1⟩
  rcases le_or_gt 0 ((f - 1) * (a * c + b * (1 - J) - c) + d * k * (a - 1) + b * i * k + c * i * m - d * m * (1 - J)) with T2 | T2
  · exact S.leafP T2 W.1
  obtain ⟨f1, Z⟩ := C.C67 T2
  rcases le_or_gt 1 ((-I) * (-u)) with q | q
  · exact S.leafO f1 Z q
  · exact S.leafN2 f1 Z q W.2
end Sol

/-- **`H > 0`, `I ≤ 0`, `N ≤ 0`.** The hypotheses are those of the first region and `N ≤ 0`. Every linear
image is locally Rupert. -/
theorem isLocallyRupert_of_nonpositive (x : Fin 7 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ) (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (mle : m ≤ b) (front : (1 - b) * k + m * (1 - J - c) < 0) (far : 1 - c - k + J * (m - b) < 0)
    (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m)) (K : b * (1 - i) ≤ d * (a - 1)) (H0 : 0 < H) (S0 : b * s0 < H + m)
    (ck : 1 ≤ c + k) (km : k < J * m) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) (SS : 1 < (b * J + c) * s0)
    (Nn : b * (1 - f) + d * (m - a) ≤ 0) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R', L⟩ := exists_ring h
  have W : StoppedWall.Ring x U V a b m i d f J c k := R'
  have a0 : 0 < a := L.a0
  have b0 : 0 < b := L.b0
  have J0 : 0 < J := L.J0
  have J1 : J < 1 := L.J1
  have k0 : 0 < k := L.k0
  have w0 : 0 < b * f - d * m := sub_pos.2 L.L0
  have e0 : 0 < i * b - d := sub_pos.2 L.di
  obtain ⟨R, hR⟩ : ∃ q, q = (c * s1 + k) / (1 - J) := ⟨_, rfl⟩
  have eR : R * (1 - J) = c * s1 + k := by rw [hR]; exact div_mul_cancel₀ _ (sub_pos.2 J1).ne'
  obtain ⟨G, hG⟩ : ∃ q, q = (b * (1 - i) - d * (a - 1)) / (b * f - d * m) := ⟨_, rfl⟩
  have eG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by rw [hG]; exact div_mul_cancel₀ _ w0.ne'
  obtain ⟨u, hu⟩ : ∃ q, q = (m * G + 1 - a) / b := ⟨_, rfl⟩
  have eu : u * b = m * G + 1 - a := by rw [hu]; exact div_mul_cancel₀ _ b0.ne'
  obtain ⟨N, hN⟩ : ∃ q, q = (b * (1 - f) + d * (m - a)) / (i * b - d) := ⟨_, rfl⟩
  have eN : N * (i * b - d) = b * (1 - f) + d * (m - a) := by rw [hN]; exact div_mul_cancel₀ _ e0.ne'
  obtain ⟨v, hv⟩ : ∃ q, q = (N + m - a) / b := ⟨_, rfl⟩
  have ev : v * b = N + m - a := by rw [hv]; exact div_mul_cancel₀ _ b0.ne'
  obtain ⟨F, hF⟩ : ∃ q, q = (1 - J - c) / k := ⟨_, rfl⟩
  have eF : F * k = 1 - J - c := by rw [hF]; exact div_mul_cancel₀ _ k0.ne'
  obtain ⟨I, hI⟩ : ∃ q, q = (1 - c - k) / J := ⟨_, rfl⟩
  have eI : I * J = 1 - c - k := by rw [hI]; exact div_mul_cancel₀ _ J0.ne'
  have es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := L.es
  have e1 : J * H + c * s0 + k = 1 := L.e1
  have e2 : i * H - d * s0 + f = 1 := L.e2
  have hf := forms W es eR eG eu eF e1 e2 eN ev eI
  obtain ⟨R2, H1, F1, -, s0', -, -⟩ := PairsOfRows.bounds W a0 hf
  have B1 : i - d + F * f < 1 := by
    have := below W (hf 4) (Minimality.TricappedViews.off W.a4 1 5 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this
    linarith
  have del : 0 < c * (a - 1 - m) - b * (J + k - 1) := by linarith
  have C : Hy a b m i d f J c k H s0 s1 R G N u v F I :=
    ⟨a0, b0, L.m0, L.i0, L.d0, L.f0, L.c0, k0, L.iJ, J1, L.di, L.L0, L.s10, L.s01, L.mb, L.R1, e1, e2, es, eR, eG, eu, eF, eN, ev, eI,
      R2, H0, H1, s0', F1, sub_pos.2 S0, del, sub_nonpos.2 K, am, mle, front, far, ck, km, T, SS, Nn, B1⟩
  exact Sol.all (U := U) (V := V) ⟨W, hf, C⟩

end MinimalityExtra.SecondHeight
