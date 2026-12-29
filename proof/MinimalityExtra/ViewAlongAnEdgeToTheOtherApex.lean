module

public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.HeightsInAFacePlane
public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.ReciprocalViews
public import MinimalityExtra.LeverPentagon

/-!
# A bipyramid over a pentagon: the view along the edge from a base vertex to the other apex

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`, and `C` is the vertex `2`.
The view along the edge from `2` to `6` has a pentagon as its shadow (`2 3 4 0 1` or `6 3 4 0 1`, and at one boundary a hexagon).

- Heights: `no_one`, `no_two`, `no_three`, `no_four` exclude cases of two peaks; `two_peaks` says what is left.
- `usual`, `wrong`, `boundary`: the three ends.
- `peak`, `rises`: the views.
- `isLocallyRupert_of_shape`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace EdgeToTheOtherApex

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of exists_view)
open SweepThroughAFace (view inner_view ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- What the height argument uses about the numbers. -/
structure Shape (a b m i d f J c k H s0 s1 : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  m0 : 0 < m
  i0 : 0 < i
  d0 : 0 < d
  c0 : 0 < c
  k0 : 0 < k
  iJ : i < J
  J1 : J < 1
  e1 : J * H + c * s0 + k = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  s01 : s1 < s0
  s11 : s1 < 1
  R1 : 1 - J < c * s1 + k
  mb : b * s1 < m
  v1 : 1 - f - i * (a - m) < (i * b - d) * s1
  di : d < i * b
  M1 : b * J + c ≤ 1
  F0 : 1 - J - c ≤ 0
  G0 : 0 < b * (1 - i) - d * (a - 1)
  b1 : b ≤ 1
  mb' : m < b
  am : a - 1 < m
  u0Q : (1 - J) * (a - m + b * s1) < k + c * s1
  K0 : J * m < k
  side : 1 - c - k ≤ J * (b - m) ∨ (J * (b - m) < 1 - c - k ∧ b * J + c < 1 ∧ m * (1 - c) < b * k)

/-! ## The heights

`x`, `y`, `t`, `h` are the values of a linear function at `p`, `e`, `g` and `C`, so `a h = x - b y + m t`. The vertices `0` and `1` have the values `J x + c y + k t` and `i x - d y + f t`.
`v` is the value of the face `126` at `e`. -/

section Heights

variable {v x' y t h : ℝ}

private theorem no_one (S : Shape a b m i d f J c k H s0 s1) (Lv : (i * b - d) * v = 1 - f - i * (a - m)) (vZ : J * (a - m + b * v) + c * v + k < 1)
    (e : a * h = x' - b * y + m * t) (ht : h < t) (h0 : 0 ≤ h) (hB : i * x' - d * y + f * t ≤ h) (hAB : i * x' - d * y + f * t ≤ J * x' + c * y + k * t) : False := by
  have L : 0 < i * b - d := sub_pos.2 S.di
  have ex : x' = a * h + b * y - m * t := by linarith
  have fim : 0 < f - i * m := by
    have : i * m ≤ J * m := mul_le_mul_of_nonneg_right S.iJ.le S.m0.le
    have h1 : 0 < f - k - (J - i) := by
      have e1 : (1 - J) * (f - k - (J - i)) = (J - i) * (c * s1 + k - (1 - J)) + (1 - J) * (c + d) * s1 := by linear_combination -S.es
      have : 0 < (1 - J) * (f - k - (J - i)) := e1 ▸ add_pos (mul_pos (sub_pos.2 S.iJ) (by linarith [S.R1]))
        (mul_pos (mul_pos (sub_pos.2 S.J1) (add_pos S.c0 S.d0)) S.s10)
      exact pos_of_mul_pos_right this (sub_pos.2 S.J1).le
    linarith [S.K0, S.iJ]
  have vs : v < s1 := by
    have h1 := S.v1
    rw [← Lv] at h1
    exact lt_of_mul_lt_mul_left h1 L.le
  have hyv : y < v * h := by
    have e2 : (i * x' - d * y + f * t) - h = (i * b - d) * (y - v * h) + (f - i * m) * (t - h) := by
      rw [ex]; linear_combination h * Lv
    have : (i * b - d) * (y - v * h) < 0 := by linarith [mul_pos fim (sub_pos.2 ht)]
    have := neg_of_mul_neg_right this L.le
    linarith
  have ML : 0 < b * J + c - (i * b - d) := by
    have : 0 < b * (J - i) := mul_pos S.b0 (sub_pos.2 S.iJ)
    linarith [S.c0, S.d0]
  have K' : 0 < f - i * m - (k - J * m) := by
    have h1 : 0 < f - k := by
      have e1 : (1 - J) * (f - k) = (J - i) * k + (1 - J) * (c + d) * s1 + (J - i) * c * s1 := by linear_combination -S.es
      have : 0 < (1 - J) * (f - k) := e1 ▸ add_pos (add_pos (mul_pos (sub_pos.2 S.iJ) S.k0)
        (mul_pos (mul_pos (sub_pos.2 S.J1) (add_pos S.c0 S.d0)) S.s10)) (mul_pos (mul_pos (sub_pos.2 S.iJ) S.c0) S.s10)
      exact pos_of_mul_pos_right this (sub_pos.2 S.J1).le
    have : i * m ≤ J * m := mul_le_mul_of_nonneg_right S.iJ.le S.m0.le
    linarith
  have e3 : (J * x' + c * y + k * t) - (i * x' - d * y + f * t)
      = (b * J + c - (i * b - d)) * (y - v * h) - (f - i * m - (k - J * m)) * (t - h) - (1 - (J * (a - m + b * v) + c * v + k)) * h := by
    rw [ex]; linear_combination (-h) * Lv
  have p1 := mul_neg_of_pos_of_neg ML (sub_neg.2 hyv)
  have p2 := mul_pos K' (sub_pos.2 ht)
  have p3 := mul_nonneg (sub_pos.2 vZ).le h0
  linarith

/-- The difference of the heights of `0` and `1`, if the height of `1` is taken relative to `t`. -/
private theorem diff (S : Shape a b m i d f J c k H s0 s1) :
    i * ((J * x' + c * y + k * t) - (i * x' - d * y + f * t)) = (J * d + i * c) * (y - s0 * t) + (J - i) * ((i * x' - d * y + f * t) - t) := by
  linear_combination (i * t) * S.e1 - (J * t) * S.e2

private theorem no_two (S : Shape a b m i d f J c k H s0 s1) (Lv : (i * b - d) * v = 1 - f - i * (a - m))
    (e : a * h = x' - b * y + m * t) (ht : h < t) (t0 : t ≤ 0) (hB : t ≤ i * x' - d * y + f * t) (hAB : J * x' + c * y + k * t ≤ i * x' - d * y + f * t) : False := by
  have L : 0 < i * b - d := sub_pos.2 S.di
  have ex : x' = a * h + b * y - m * t := by linarith
  have vs : v < s1 := by
    have h1 := S.v1
    rw [← Lv] at h1
    exact lt_of_mul_lt_mul_left h1 L.le
  have e2 : (i * x' - d * y + f * t) - t = (i * b - d) * (y - v * t) - i * a * (t - h) := by
    rw [ex]; linear_combination t * Lv
  have hy : v * t < y := by
    have p := mul_pos (mul_pos S.i0 S.a0) (sub_pos.2 ht)
    have : 0 < (i * b - d) * (y - v * t) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right this L.le)
  have hs : s0 * t ≤ v * t := mul_le_mul_of_nonpos_right (vs.trans S.s01).le t0
  have M0 : 0 < J * d + i * c := add_pos (mul_pos (S.i0.trans S.iJ) S.d0) (mul_pos S.i0 S.c0)
  have p1 := mul_pos M0 (sub_pos.2 (hs.trans_lt hy))
  have p2 := mul_nonneg (sub_pos.2 S.iJ).le (sub_nonneg.2 hB)
  have p3 := mul_nonpos_of_nonneg_of_nonpos S.i0.le (sub_nonpos.2 hAB)
  have := diff (x' := x') (y := y) (t := t) S
  linarith

private theorem no_three (S : Shape a b m i d f J c k H s0 s1) (a1 : 1 < a) (s0' : s0 < 1)
    (e : a * h = x' - b * y + m * t) (ht : h < t) (y0 : y ≤ 0) (hA : y ≤ J * x' + c * y + k * t) (hAB : i * x' - d * y + f * t ≤ J * x' + c * y + k * t) : False := by
  have ex : x' = a * h + b * y - m * t := by linarith
  have J0 : 0 < J := S.i0.trans S.iJ
  have ji : 0 < J - i := sub_pos.2 S.iJ
  -- `S - Z > 0`
  have SZ : 0 < f - k - (J - i) * (a - m) := by
    have h1 : 0 < f - k - (J - i) := by
      have e1 : (1 - J) * (f - k - (J - i)) = (J - i) * (c * s1 + k - (1 - J)) + (1 - J) * (c + d) * s1 := by linear_combination -S.es
      have : 0 < (1 - J) * (f - k - (J - i)) := e1 ▸ add_pos (mul_pos ji (by linarith [S.R1]))
        (mul_pos (mul_pos (sub_pos.2 S.J1) (add_pos S.c0 S.d0)) S.s10)
      exact pos_of_mul_pos_right this (sub_pos.2 S.J1).le
    have : (J - i) * (a - m) ≤ (J - i) * 1 := mul_le_mul_of_nonneg_left (by linarith [S.am]) ji.le
    linarith
  -- `I` is `(1 - c - k) / J`
  obtain ⟨I, hI⟩ : ∃ I : ℝ, J * I = 1 - c - k := ⟨(1 - c - k) / J, mul_div_cancel₀ _ J0.ne'⟩
  have I1 : I < 1 := by
    have h1 : J * I < J * 1 := by
      have : c * s1 ≤ c * 1 := mul_le_mul_of_nonneg_left S.s11.le S.c0.le
      linarith [S.R1]
    exact lt_of_mul_lt_mul_left h1 J0.le
  have IH : I < H := by
    have h1 : J * (H - I) = c * (1 - s0) := by linear_combination S.e1 - hI
    have h2 : 0 < J * (H - I) := h1 ▸ mul_pos S.c0 (sub_pos.2 s0')
    exact sub_pos.1 (pos_of_mul_pos_right h2 J0.le)
  have B4 : f - k < (J - i) * I + (c + d) := by
    have h1 : i * I < i * H := mul_lt_mul_of_pos_left IH S.i0
    have h2 : d * s0 ≤ d * 1 := mul_le_mul_of_nonneg_left s0'.le S.d0.le
    have h3 := S.e2
    linarith
  have Iam : I < a - m + b := by linarith [S.mb']
  have YZ : f - k - (J - i) * (a - m) < b * J + c - (i * b - d) := by
    have := mul_lt_mul_of_pos_left Iam ji
    linarith
  have ZM : 0 < J * (a - m) + k - (1 - (b * J + c)) := by
    have h1 := mul_pos J0 (sub_pos.2 Iam)
    linarith
  have key : (J * x' + c * y + k * t) - (i * x' - d * y + f * t)
      = (b * J + c - (i * b - d)) * y - (f - k - (J - i) * (a - m)) * t - (J - i) * a * (t - h) := by
    rw [ex]; ring
  have p1 := mul_pos (mul_pos ji S.a0) (sub_pos.2 ht)
  rcases le_or_gt t 0 with t0 | t0
  · have p2 : (b * J + c - (i * b - d)) * t ≤ (f - k - (J - i) * (a - m)) * t := mul_le_mul_of_nonpos_right YZ.le t0
    have ML : 0 < b * J + c - (i * b - d) := SZ.trans YZ
    have yt : t < y := lt_of_mul_lt_mul_left (a := b * J + c - (i * b - d)) (by linarith) ML.le
    have e2 : (J * x' + c * y + k * t) - y = (J * (a - m) + k - (1 - (b * J + c))) * t - (1 - (b * J + c)) * (y - t) - J * a * (t - h) := by
      rw [ex]; ring
    have p3 := mul_nonpos_of_nonneg_of_nonpos ZM.le t0
    have p4 := mul_nonneg (sub_nonneg.2 S.M1) (sub_pos.2 yt).le
    have p5 := mul_pos (mul_pos J0 S.a0) (sub_pos.2 ht)
    linarith
  · have p2 := mul_pos SZ t0
    have p3 := mul_nonpos_of_nonneg_of_nonpos (SZ.trans YZ).le y0
    linarith

private theorem no_four (S : Shape a b m i d f J c k H s0 s1) (s0' : s0 < 1) (e : a * h = x' - b * y + m * t) (ht : h < t) (y0 : 0 ≤ y)
    (hAy : J * x' + c * y + k * t ≤ y) (hAB : J * x' + c * y + k * t ≤ i * x' - d * y + f * t) (hB : t ≤ i * x' - d * y + f * t) : False := by
  have J0 : 0 < J := S.i0.trans S.iJ
  have M0 : 0 < J * d + i * c := add_pos (mul_pos J0 S.d0) (mul_pos S.i0 S.c0)
  have s00 : 0 < s0 := S.s10.trans S.s01
  have ys : y ≤ s0 * t := by
    have p2 := mul_nonneg (sub_pos.2 S.iJ).le (sub_nonneg.2 hB)
    have p3 := mul_nonpos_of_nonneg_of_nonpos S.i0.le (sub_nonpos.2 hAB)
    have := diff (x' := x') (y := y) (t := t) S
    have h1 : (J * d + i * c) * (y - s0 * t) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h1 M0
    linarith
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_right (y0.trans ys) s00
  have JB : J * (i * x' - d * y + f * t) ≤ i * ((1 - c) * y - k * t) - J * d * y + J * f * t := by
    have := mul_le_mul_of_nonneg_left (show J * x' ≤ (1 - c) * y - k * t by linarith) S.i0.le
    linarith
  have JBt : J * t ≤ J * (i * x' - d * y + f * t) := mul_le_mul_of_nonneg_left hB J0.le
  have es0 : s0 * (J * d + i * c) = i - J - i * k + J * f := by linear_combination i * S.e1 - J * S.e2
  rcases t0.lt_or_eq with t0 | t0
  · have low : 0 < J * (1 - f) + i * k := by
      have icd : J * d + i * c < i := by
        have h1 : J * d < J * (i * b) := mul_lt_mul_of_pos_left S.di J0
        have h2 : i * (b * J + c) ≤ i * 1 := mul_le_mul_of_nonneg_left S.M1 S.i0.le
        linear_combination h1 + h2
      have : s0 * (J * d + i * c) ≤ 1 * (J * d + i * c) := mul_le_mul_of_nonneg_right s0'.le M0.le
      linarith
    have key : 0 ≤ (i * (1 - c) - J * d) * y - (J * (1 - f) + i * k) * t := by linear_combination JB + JBt
    rcases le_or_gt (i * (1 - c) - J * d) 0 with q | q
    · have := mul_nonpos_of_nonpos_of_nonneg q y0
      linarith [mul_pos low t0]
    · have h1 := mul_le_mul_of_nonneg_left ys q.le
      have e2 : (i * (1 - c) - J * d) * (s0 * t) - (J * (1 - f) + i * k) * t = -(i * (1 - s0) * t) := by linear_combination (-t) * es0
      linarith [mul_pos (mul_pos S.i0 (sub_pos.2 s0')) t0]
  · subst t0
    have y' : y = 0 := le_antisymm (by simpa using ys) y0
    subst y'
    have x0 : 0 ≤ x' := nonneg_of_mul_nonneg_right (by simpa using hB) S.i0
    have : a * h < 0 := mul_neg_of_pos_of_neg S.a0 ht
    linarith

/-- With two peaks at both pentagons, only one of the four cases is left, and there `1` is below `6`. -/
private theorem two_peaks (S : Shape a b m i d f J c k H s0 s1) (Lv : (i * b - d) * v = 1 - f - i * (a - m)) (vZ : J * (a - m + b * v) + c * v + k < 1)
    (a1 : 1 < a) (s0' : s0 < 1) (e : a * h = x' - b * y + m * t) (ht : h < t)
    (two : TwoPeaksAtAnEdge h t 0 y (J * x' + c * y + k * t) (i * x' - d * y + f * t)) :
    0 ≤ y ∧ J * x' + c * y + k * t ≤ y ∧ J * x' + c * y + k * t ≤ i * x' - d * y + f * t ∧ 0 ≤ t := by
  rcases two with ⟨h0, hB, hh⟩ | ⟨t0, hB, hh⟩ | ⟨y0, hA, hB, -⟩ | ⟨hAB, hAy, y0, hh⟩
  · exact (no_one S Lv vZ e ht h0 hB (by rcases hh with ⟨-, -, q⟩ | ⟨q, -, -⟩ <;> exact q)).elim
  · exact (no_two S Lv e ht t0 hB (by rcases hh with ⟨-, -, q⟩ | ⟨q, -, -⟩ <;> exact q)).elim
  · exact (no_three S a1 s0' e ht y0 hA hB).elim
  · refine ⟨y0, hAy, hAB, ?_⟩
    rcases hh with q | q | ⟨-, q⟩
    · exact (no_four S s0' e ht y0 hAy hAB q).elim
    · exact q.trans ht.le
    · exact q

/-- The usual side: the row of the view next to `p - b e + (b - I) g` finishes. -/
private theorem usual (S : Shape a b m i d f J c k H s0 s1) (s0' : s0 < 1) (e : a * h = x' - b * y + m * t) (ht : h < t)
    (y0 : 0 ≤ y) (hAy : J * x' + c * y + k * t ≤ y) (hAB : J * x' + c * y + k * t ≤ i * x' - d * y + f * t) (t0 : 0 ≤ t)
    (row : 0 ≤ J * (x' - b * y) + (b * J - (1 - c - k)) * t) (tight : b * J + c = 1 → J * (x' - b * y) + (b * J - (1 - c - k)) * t = 0 → (1 - c - k) * t ≤ J * x') : False := by
  have J0 : 0 < J := S.i0.trans S.iJ
  have ji : 0 < J - i := sub_pos.2 S.iJ
  have key : (J * x' + c * y + k * t) - y = (J * (x' - b * y) + (b * J - (1 - c - k)) * t) - (1 - (b * J + c)) * (y - t) := by ring
  have yt : t ≤ y := by
    rcases S.M1.lt_or_eq with M | M
    · have h1 : 0 ≤ (1 - (b * J + c)) * (y - t) := by linarith
      have := nonneg_of_mul_nonneg_right h1 (sub_pos.2 M)
      linarith
    · have z : J * (x' - b * y) + (b * J - (1 - c - k)) * t = 0 := by
        rw [M, sub_self, zero_mul] at key; linarith
      have h1 := tight M z
      have h2 : (b * J) * t ≤ (b * J) * y := by
        linear_combination h1 + z
      exact le_of_mul_le_mul_left h2 (mul_pos S.b0 J0)
  rcases t0.lt_or_eq with t0 | t0
  · have s1' : 0 < (J * d + i * c) * (1 - s0) := mul_pos (add_pos (mul_pos J0 S.d0) (mul_pos S.i0 S.c0)) (sub_pos.2 s0')
    have val : (J - i) * (1 - c - k) + J * (c + d - f + k) = (J * d + i * c) * (1 - s0) := by linear_combination i * S.e1 - J * S.e2
    have co : 0 < J * ((J - i) * b + c + d) := mul_pos J0 (add_pos (add_pos (mul_pos ji S.b0) S.c0) S.d0)
    have p1 := mul_le_mul_of_nonneg_left yt co.le
    have p2 := mul_nonneg ji.le row
    have p3 := mul_pos (val ▸ s1') t0
    have p4 := mul_nonpos_of_nonneg_of_nonpos J0.le (sub_nonpos.2 hAB)
    have : 0 < J * ((J * x' + c * y + k * t) - (i * x' - d * y + f * t)) := by linear_combination p1 + p2 + p3
    linarith
  · subst t0
    have xb : b * y ≤ x' := sub_nonneg.1 (nonneg_of_mul_nonneg_right (by simpa using row) J0)
    have by0 : 0 ≤ b * y := mul_nonneg S.b0.le y0
    have p1 := mul_nonneg ji.le (by0.trans xb)
    have p2 := mul_nonneg (add_pos S.c0 S.d0).le y0
    have y' : (c + d) * y ≤ 0 := by linear_combination p1 + hAB
    have y1 : y = 0 := le_antisymm (nonpos_of_mul_nonpos_right y' (add_pos S.c0 S.d0)) y0
    subst y1
    have x1 : x' ≤ 0 := nonpos_of_mul_nonpos_right (show (J - i) * x' ≤ 0 by linear_combination hAB) ji
    have : a * h < 0 := mul_neg_of_pos_of_neg S.a0 ht
    linarith

/-- The wrong side: `0` is above `4`. -/
private theorem wrong (S : Shape a b m i d f J c k H s0 s1) (a1 : 1 < a) (w2 : b * J + c < 1) (w3 : m * (1 - c) < b * k)
    (e : a * h = x' - b * y + m * t) (ht : h < t) (h0 : 0 ≤ h) (xh : x' ≤ h) (hAy : J * x' + c * y + k * t ≤ y) : False := by
  have J0 : 0 < J := S.i0.trans S.iJ
  have t0 : 0 < t := h0.trans_lt ht
  have by' : b * y ≤ m * t := by
    have := mul_le_mul_of_nonneg_right a1.le h0
    linarith
  have key : (J * x' + c * y + k * t) - y = J * a * h - (1 - (b * J + c)) * y + (k - J * m) * t := by
    linear_combination (-J) * e
  have p1 := mul_le_mul_of_nonneg_left by' (sub_pos.2 w2).le
  have p2 := mul_pos (sub_pos.2 w3) t0
  have p3 := mul_nonneg (mul_nonneg J0.le S.a0.le) h0
  have p4 := mul_nonpos_of_nonneg_of_nonpos S.b0.le (sub_nonpos.2 hAy)
  have : 0 < b * ((J * x' + c * y + k * t) - y) := by
    rw [key]
    linear_combination p1 + p2 + mul_nonneg S.b0.le p3
  linarith

/-- The boundary `b = 1`, `J + c = 1`: with two peaks at the pentagon `2 3 4 0 1`, the hexagon `6 3 4 5 0 1` is unimodal. -/
private theorem boundary (S : Shape a b m i d f J c k H s0 s1) (Lv : (i * b - d) * v = 1 - f - i * (a - m)) (vZ : J * (a - m + b * v) + c * v + k < 1)
    (a1 : 1 < a) (s0' : s0 < 1) (e : a * h = x' - b * y + m * t) (ht : h < t) (b1 : b = 1) (Jc : J + c = 1)
    (row : 0 ≤ J * (x' - b * y) + (b * J - (1 - c - k)) * t) (tight : b * J + c = 1 → J * (x' - b * y) + (b * J - (1 - c - k)) * t = 0 → (1 - c - k) * t ≤ J * x')
    (two : ¬ TwoFaces.UnimodalOutline ![h, 0, y, J * x' + c * y + k * t, i * x' - d * y + f * t]) :
    x' < y ∧ y ≤ 0 ∧ 0 < t ∧ J * x' + c * y + k * t < i * x' - d * y + f * t := by
  have J0 : 0 < J := S.i0.trans S.iJ
  have rk : b * J - (1 - c - k) = k := by rw [b1]; linear_combination Jc
  have Ay : (J * x' + c * y + k * t) - y = J * (x' - b * y) + (b * J - (1 - c - k)) * t := by
    rw [rk, b1]; linear_combination y * Jc
  -- if `0` is not above `4`, then `4` is above `6`
  have low : J * x' + c * y + k * t ≤ y → J * x' + c * y + k * t = y ∧ t ≤ y := by
    intro hAy
    have z : J * (x' - b * y) + (b * J - (1 - c - k)) * t = 0 := by linarith
    have h1 := tight (by rw [b1, one_mul]; exact Jc) z
    rw [rk, b1, one_mul] at z
    refine ⟨by linarith, le_of_mul_le_mul_left (a := J) ?_ J0⟩
    have : 1 - c = J := by linarith
    linear_combination h1 + z + (-t) * this
  rcases EdgeRow.not_unimodalOutline.1 two with ⟨hB, h0, -, hAy⟩ | ⟨hB, h0, -, hAB⟩ | ⟨-, y0, hA, hAB⟩ | ⟨-, y0, hAB, -⟩ | ⟨y0, hAy, hAB, -⟩
  · obtain ⟨q1, q2⟩ := low hAy
    exact (no_one S Lv vZ e ht h0 hB (by linarith)).elim
  · exact (no_one S Lv vZ e ht h0 hB hAB).elim
  · exact (no_three S a1 s0' e ht y0 hA hAB).elim
  · have t0 : 0 < t := by
      have h1 : J * (a * h - a * t) < 0 := mul_neg_of_pos_of_neg J0 (by linarith [mul_lt_mul_of_pos_left ht S.a0])
      have h2 : J * (a * h - a * t) = (J * (x' - b * y) + (b * J - (1 - c - k)) * t) - (J * a - J * m + k) * t := by
        rw [rk]; linear_combination J * e
      have h3 : 0 < J * a - J * m + k := by
        have : J * m < J * a := mul_lt_mul_of_pos_left (by linarith [S.mb', S.b1]) J0
        linarith [S.k0]
      exact pos_of_mul_pos_right (show 0 < (J * a - J * m + k) * t by linarith) h3.le
    refine ⟨?_, y0, t0, ?_⟩
    · rcases lt_or_ge x' y with q | q
      · exact q
      -- otherwise `4` is below `6` and `2` is too high
      exfalso
      have h1 : J * x' + c * y + k * t ≤ y → False := fun q' => by
        have := (low q').2
        linarith
      refine h1 ?_
      have h2 : a * h ≥ m * t := by rw [e, b1]; linarith
      have h3 : 0 < h := pos_of_mul_pos_right ((mul_pos S.m0 t0).trans_le h2) S.a0.le
      rcases EdgeRow.not_unimodalOutline.1 two with ⟨-, -, -, q'⟩ | ⟨hB, -, -, hAB⟩ | ⟨q', -⟩ | ⟨q', -⟩ | ⟨-, q', -⟩
      · exact q'
      · exact (no_one S Lv vZ e ht h3.le hB hAB).elim
      · exact absurd q' (not_le.2 h3)
      · exact absurd q' (not_le.2 h3)
      · exact q'
    · by_contra! q
      refine no_three S a1 s0' e ht y0 ?_ q
      linarith
  · obtain ⟨q1, q2⟩ := low hAy
    exact (no_four S s0' e ht y0 hAy hAB (by linarith)).elim

end Heights

/-! ## The views -/

private theorem ev_pos (g : ℝ → ℝ) (cg : Continuous g) (h : 0 < g 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε :=
  ((cg.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- A view next to `W` with a pentagon outline, and unimodal heights along `W`. -/
private theorem peak {W : ℝ³} {r : Fin 5 → Fin 7} (hr : Function.Injective r) (near : W ∈ closure {w | HasOutline x w r})
    (one : TwoFaces.UnimodalOutline fun j => ⟪W, x (r j) - x 3⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨p, hp⟩ := one
  have nr : ∀ a' b' : ℝ³, ⟪W, a' - x 3⟫ < ⟪W, b' - x 3⟫ → ∀ᶠ w in 𝓝 W, ⟪a', w⟫ < ⟪b', w⟫ := fun a' b' h => by
    rw [inner_sub_right, inner_sub_right, sub_lt_sub_iff_right, real_inner_comm, real_inner_comm b'] at h
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  have ev : ∀ᶠ w in 𝓝 W, ∀ j, j ≠ p → j ≠ p + 1 → ⟪x (r j), w⟫ < ⟪x (r (j - 1)), w⟫ ∨ ⟪x (r j), w⟫ < ⟪x (r (j + 1)), w⟫ := by
    refine eventually_all.2 fun j => ?_
    by_cases h1 : j = p
    · exact .of_forall fun _ h => absurd h1 h
    by_cases h2 : j = p + 1
    · exact .of_forall fun _ _ h => absurd h2 h
    rcases hp j h1 h2 with h | h
    · exact (nr _ _ h).mono fun _ h _ _ => .inl h
    · exact (nr _ _ h).mono fun _ h _ _ => .inr h
  obtain ⟨w, ho, hw⟩ := ((mem_closure_iff_frequently.1 near).and_eventually ev).exists
  exact LeverPentagon.locallyRupert_of_outline (by decide) hr ho p hw

/-- The values of the face normals next to the view `W`. -/
private structure Data (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (W : ℝ³) (η : ℝ) : Prop where
  w0 : W ≠ 0
  U0 : ⟪U 0, W⟫ < 0
  U1 : ⟪U 1, W⟫ < 0
  U2 : ⟪U 2, W⟫ < 0
  U3 : ⟪U 3, W⟫ < 0
  V0 : 0 < ⟪V 0, W⟫
  V1 : ⟪V 1, W⟫ = 0
  V2 : ⟪V 2, W⟫ = 0
  V3 : 0 < ⟪V 3, W⟫
  V4 : 0 < ⟪V 4, W⟫
  t1 : 0 < ⟪V 1, view x (-η) 0 1⟫
  t2 : 0 < ⟪V 2, view x (-η) 0 1⟫

private theorem near_C (R : Ring x U V a b m i d f J c k) {W : ℝ³} {η : ℝ} (D : Data x U V W η)
    (U4 : ⟪U 4, W⟫ < 0 ∨ ⟪U 4, W⟫ = 0 ∧ ⟪U 4, view x (-η) 0 1⟫ < 0) : W ∈ closure {w | HasOutline x w ![2, 3, 4, 0, 1]} := by
  rw [mem_closure_iff]
  intro O oO wO
  obtain ⟨w, hw, pos⟩ := exists_view ![V 0, V 1, V 2, V 3, V 4, -U 0, -U 1, -U 2, -U 3, -U 4] W (view x (-η) 0 1) (fun j => by
    fin_cases j <;> simp [inner_neg_left]
    exacts [.inl D.V0, .inr ⟨D.V1, D.t1⟩, .inr ⟨D.V2, D.t2⟩, .inl D.V3, .inl D.V4, .inl D.U0, .inl D.U1, .inl D.U2, .inl D.U3, U4]) oO wO
  have v : ∀ n : Fin 5, 0 < ⟪V n, w⟫ := fun n => by fin_cases n; exacts [pos 0, pos 1, pos 2, pos 3, pos 4]
  have u : ∀ n : Fin 5, ⟪U n, w⟫ < 0 := fun n => by
    have neg : ∀ {z : ℝ³}, 0 < ⟪-z, w⟫ → ⟪z, w⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
    fin_cases n; exacts [neg (pos 5), neg (pos 6), neg (pos 7), neg (pos 8), neg (pos 9)]
  have w0 : w ≠ 0 := by
    rintro rfl
    have := v 0
    rw [inner_zero_right] at this
    exact lt_irrefl _ this
  refine ⟨w, hw, outline_of R w0 _ ![7, 8, 9, 5, 6] ![2, 3, 4, 0, 1] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · fin_cases j
    exacts [v 2, v 3, v 4, v 0, v 1]
  · fin_cases j
    exacts [u 2, u 3, u 4, u 0, u 1]

private theorem near_Q (R : Ring x U V a b m i d f J c k) {W : ℝ³} {η : ℝ} (D : Data x U V W η) (U4 : ⟪U 4, W⟫ < 0) :
    W ∈ closure {w | HasOutline x w ![6, 3, 4, 0, 1]} := by
  rw [mem_closure_iff]
  intro O oO wO
  obtain ⟨w, hw, pos⟩ := exists_view ![V 0, -V 1, -V 2, V 3, V 4, -U 0, -U 1, -U 2, -U 3, -U 4] W (-view x (-η) 0 1) (fun j => by
    fin_cases j <;> simp [inner_neg_left, inner_neg_right]
    exacts [.inl D.V0, .inr ⟨D.V1, D.t1⟩, .inr ⟨D.V2, D.t2⟩, .inl D.V3, .inl D.V4, .inl D.U0, .inl D.U1, .inl D.U2, .inl D.U3, .inl U4]) oO wO
  have neg : ∀ {z : ℝ³}, 0 < ⟪-z, w⟫ → ⟪z, w⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
  have u : ∀ n : Fin 5, ⟪U n, w⟫ < 0 := fun n => by
    fin_cases n; exacts [neg (pos 5), neg (pos 6), neg (pos 7), neg (pos 8), neg (pos 9)]
  have v0 : 0 < ⟪V 0, w⟫ := pos 0
  have v1 : ⟪V 1, w⟫ < 0 := neg (pos 1)
  have v2 : ⟪V 2, w⟫ < 0 := neg (pos 2)
  have v3 : 0 < ⟪V 3, w⟫ := pos 3
  have v4 : 0 < ⟪V 4, w⟫ := pos 4
  have w0 : w ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at v0
    exact lt_irrefl _ v0
  refine ⟨w, hw, outline_of R w0 _ ![8, 8, 9, 5, 5] ![7, 3, 4, 0, 6] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · fin_cases j
    exacts [v3, v3, v4, v0, v0]
  · fin_cases j
    exacts [v2, u 3, u 4, u 0, v1]

/-- The hexagon `6 3 4 5 0 1` next to `W`, if `U 4` vanishes there. -/
private theorem hexagon (R : Ring x U V a b m i d f J c k) {W : ℝ³} {η : ℝ} (D : Data x U V W η) (U4 : ⟪U 4, W⟫ = 0) (t4 : ⟪U 4, view x (-η) 0 1⟫ < 0)
    (E : 0 ≤ ⟪x 3 - x 4, W⟫) (tE : ⟪x 3 - x 4, view x (-η) 0 1⟫ < 0) (PE : ⟪x 5 - x 4, W⟫ < 0) (AB : ⟪x 0 - x 1, W⟫ < 0) (DQ : ⟪x 3 - x 6, W⟫ < 0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨w, ⟨hPE, hAB, hDQ⟩, pos⟩ := exists_view ![V 0, -V 1, -V 2, V 3, V 4, -U 0, -U 1, -U 2, -U 3, U 4, x 3 - x 4] W (-view x (-η) 0 1) (fun j => by
      fin_cases j <;> simp only [Matrix.cons_val, Fin.reduceFinMk, inner_neg_left, inner_neg_right, Left.neg_pos_iff, neg_neg, neg_eq_zero]
      exacts [.inl D.V0, .inr ⟨D.V1, D.t1⟩, .inr ⟨D.V2, D.t2⟩, .inl D.V3, .inl D.V4, .inl D.U0, .inl D.U1, .inl D.U2, .inl D.U3, .inr ⟨U4, t4⟩,
        E.lt_or_eq.imp_right fun h => ⟨h.symm, tE⟩])
    (O := {w | ⟪x 5 - x 4, w⟫ < 0 ∧ ⟪x 0 - x 1, w⟫ < 0 ∧ ⟪x 3 - x 6, w⟫ < 0})
    (by
      have o : ∀ n : ℝ³, IsOpen {w : ℝ³ | ⟪n, w⟫ < 0} := fun n => isOpen_lt (by fun_prop) continuous_const
      exact (o _).inter ((o _).inter (o _)))
    ⟨PE, AB, DQ⟩
  have neg : ∀ {z : ℝ³}, 0 < ⟪-z, w⟫ → ⟪z, w⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
  have u0 : ⟪U 0, w⟫ < 0 := neg (pos 5)
  have u3 : ⟪U 3, w⟫ < 0 := neg (pos 8)
  have u4 : 0 < ⟪U 4, w⟫ := pos 9
  have v0 : 0 < ⟪V 0, w⟫ := pos 0
  have v1 : ⟪V 1, w⟫ < 0 := neg (pos 1)
  have v2 : ⟪V 2, w⟫ < 0 := neg (pos 2)
  have v3 : 0 < ⟪V 3, w⟫ := pos 3
  have ED : 0 < ⟪x 3 - x 4, w⟫ := pos 10
  have w0 : w ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at v0
    exact lt_irrefl _ v0
  have O : HasOutline x w ![6, 3, 4, 5, 0, 1] := by
    refine outline_of R w0 _ ![8, 8, 4, 4, 5, 5] ![7, 3, 3, 0, 0, 6] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [v3, v3, u4, u4, v0, v0]
    · fin_cases j
      exacts [v2, u3, u3, u0, u0, v1]
  rw [inner_sub_left, sub_neg] at hPE hAB hDQ
  rw [inner_sub_left, sub_pos] at ED
  refine LeverPentagon.locallyRupert_of_outline (k := 5) (by decide) (by decide) O 5 fun j j5 j0 => ?_
  fin_cases j
  · exact absurd rfl j0
  · exact .inl hDQ
  · exact .inl ED
  · exact .inl hPE
  · exact .inr hAB
  · exact absurd rfl j5

/-- In a view next to the quadrilateral `5 4 6 2`, the diagonal `5 6` is in front, so the directions from `2` to `6` and to `5` rise. -/
private theorem rises (R : Ring x U V a b m i d f J c k) {R' G N l u : ℝ} (Vs : ValuesAnyG x U V a b m i d f J c k s1 R' H s0 G N)
    (a0 : 0 < a) (b0 : 0 < b) (m0 : 0 < m) (q : 0 < a + b - 1 - m) (G0 : 0 < G)
    (l1 : 1 < l) (um : m < u) (h4 : 0 < l - b + (1 - J - c) / k * u) (h9 : 0 < (1 - c - k) / J * l - b + u)
    (h6 : 0 < N * (l - 1) + a + u - m) (lub : 0 < l + u - b) :
    RisesInView x (view x l (-b) u) (x 6 - x 2) ∧ RisesInView x (view x l (-b) u) (x 5 - x 2) := by
  have l0 : 0 < l := one_pos.trans l1
  have u0 : 0 < u := m0.trans um
  have P : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) → 0 < g l (-b) u → 0 < ⟪n, view x l (-b) u⟫ :=
    fun ⟨t, t0, h⟩ p => by rw [h]; exact mul_pos t0 p
  have M : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) → g l (-b) u < 0 → ⟪n, view x l (-b) u⟫ < 0 :=
    fun ⟨t, t0, h⟩ p => by rw [h]; exact mul_neg_of_pos_of_neg t0 p
  have u1 : 0 < ⟪U 1, view x l (-b) u⟫ := P (g := fun vp ve vg => vp + (m * G + 1 - a) / b * ve + G * vg) Vs.u1 (by
    have e : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ b0.ne']
    have := mul_pos G0 (sub_pos.2 um)
    rw [e]; linarith)
  have u2 : ⟪U 2, view x l (-b) u⟫ < 0 := M (g := fun _ ve vg => -(m / b) * ve - vg) Vs.u2 (by
    have e : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ b0.ne']
    rw [e]; linarith)
  have u3 : ⟪U 3, view x l (-b) u⟫ < 0 := M (g := fun _ _ vg => -vg) Vs.u3 (by linarith)
  have u4 : 0 < ⟪U 4, view x l (-b) u⟫ := P (g := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) Vs.u4 (by linarith)
  have v1 : 0 < ⟪V 1, view x l (-b) u⟫ := P (g := fun vp ve vg => N * vp + (N + m - a) / b * ve + vg) Vs.v1 (by
    have e : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ b0.ne']
    rw [e]; linarith)
  have v2 : ⟪V 2, view x l (-b) u⟫ < 0 := M (g := fun vp ve _ => -vp - ve / b) Vs.v2 (by
    rw [neg_div, div_self b0.ne']; linarith)
  have v3 : ⟪V 3, view x l (-b) u⟫ < 0 := M (g := fun vp _ _ => -vp) Vs.v3 (by linarith)
  have v4 : 0 < ⟪V 4, view x l (-b) u⟫ := P (g := fun vp ve vg => (1 - c - k) / J * vp + ve + vg) Vs.v4 (by linarith)
  have w0 : view x l (-b) u ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at u1
    exact lt_irrefl _ u1
  have O : HasOutline x (view x l (-b) u) ![5, 4, 6, 2] := by
    refine outline_of R w0 _ ![4, 9, 6, 1] ![3, 8, 7, 2] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [u4, v4, v1, u1]
    · fin_cases j
      exacts [u3, v3, v2, u2]
  -- the diagonals meet
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = a * (l + u - b) / (a + b - 1 - m) := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ div_pos (mul_pos a0 lub) q
  have ep : p * (a + b - 1 - m) = a * (l + u - b) := by rw [hp, div_mul_cancel₀ _ q.ne']
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = b + b * p / a := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ add_pos b0 (div_pos (mul_pos b0 p0) a0)
  obtain ⟨al, hal⟩ : ∃ al : ℝ, al = l + p / a := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ ga : ℝ, ga = u + m * p / a := ⟨_, rfl⟩
  have al0 : 0 < al := hal ▸ add_pos l0 (div_pos p0 a0)
  have ga0 : 0 < ga := hga ▸ add_pos u0 (div_pos (mul_pos m0 p0) a0)
  have sum : al + ga = p + n := by
    rw [hal, hga, hn]
    field_simp
    linear_combination -ep
  have T : 0 < al + ga := add_pos al0 ga0
  obtain ⟨y, hy⟩ : ∃ y : ℝ³, y = (al / (al + ga)) • x 5 + (ga / (al + ga)) • x 6 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ³, z = (n / (al + ga)) • x 4 + (p / (al + ga)) • x 2 := ⟨_, rfl⟩
  have ys : y ∈ openSegment ℝ (x 5) (x 6) :=
    ⟨_, _, div_pos al0 T, div_pos ga0 T, by rw [← add_div, div_self T.ne'], hy.symm⟩
  have zs : z ∈ openSegment ℝ (x 4) (x 2) :=
    ⟨_, _, div_pos n0 T, div_pos p0 T, by rw [← add_div, add_comm n, ← sum, div_self T.ne'], hz.symm⟩
  have yz : y - z = (1 / (al + ga)) • view x l (-b) u := by
    have hm : x 2 = x 3 + (1 / a) • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      have h : a • (x 2 - x 3) = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) := by rw [R.hm]; module
      rw [← h, one_div, inv_smul_smul₀ a0.ne', add_sub_cancel]
    have main : al • x 5 + ga • x 6 - n • x 4 - p • x 2 = view x l (-b) u := by
      have en : n = al + ga - p := by linarith
      have c1 : al - p / a = l := by rw [hal]; ring
      have c2 : p * b / a - n = -b := by rw [hn]; ring
      have c3 : ga - p * m / a = u := by rw [hga]; ring
      have key : al • x 5 + ga • x 6 - n • x 4 - p • x 2
          = (al - p / a) • (x 5 - x 3) + (p * b / a - n) • (x 4 - x 3) + (ga - p * m / a) • (x 6 - x 3) := by
        rw [hm, en]; module
      rw [key, c1, c2, c3, view]
    have T' := T.ne'
    have yz' : (al + ga) • (y - z) = view x l (-b) u := by
      have e1 : (al + ga) * (al / (al + ga)) = al := mul_div_cancel₀ _ T'
      have e2 : (al + ga) * (ga / (al + ga)) = ga := mul_div_cancel₀ _ T'
      have e3 : (al + ga) * (n / (al + ga)) = n := mul_div_cancel₀ _ T'
      have e4 : (al + ga) * (p / (al + ga)) = p := mul_div_cancel₀ _ T'
      rw [← main, hy, hz]
      simp only [smul_sub, smul_add, smul_smul, e1, e2, e3, e4]
      abel
    rw [← yz', one_div, inv_smul_smul₀ T']
  have seg : ∀ d' : ℝ³, ∀ q' ∈ segment ℝ (x 5) (x 6), q' - x 2 = d' → RisesInView x (view x l (-b) u) d' := fun d' q' hq' e =>
    ⟨![5, 4, 6, 2], by decide, O, ⟨y, ys, z, zs, _, (div_pos one_pos T).le, yz⟩, q', hq', x 2, right_mem_segment _ _ _, 1, one_pos, by rw [one_smul]; exact e⟩
  exact ⟨seg _ (x 6) (right_mem_segment _ _ _) rfl, seg _ (x 5) (left_mem_segment _ _ _) rfl⟩

/-! ## The theorem -/

private theorem normal_comp {y : Fin 7 → ℝ³} {s t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal y s n) (σ : Fin 7 → Fin 7) (ht : ∀ j, j ∈ t ↔ σ j ∈ s) :
    IsOuterNormal (fun j => y (σ j)) t n := fun j hj l => by
  have := h (σ j) ((ht j).1 hj) (σ l)
  exact ⟨fun q => this.1 ((ht l).1 q), fun q => this.2 fun q' => q ((ht l).2 q')⟩

set_option maxHeartbeats 1000000 in
/-- The solid with the ten faces and numbers of this shape is locally Rupert. -/
theorem isLocallyRupert_of_shape (R : Ring x U V a b m i d f J c k) (S : Shape a b m i d f J c k H s0 s1) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have J0 : 0 < J := S.i0.trans S.iJ
  have j0 : 0 < 1 - i := sub_pos.2 (S.iJ.trans S.J1)
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, (1 - i) * R' = f - d * s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨R1, nR, H', s0', G, N, A2, B2, Vs, G0'⟩ := OneLabel.faces R S.es hR'
  have G0 : 0 < G := G0' (by linarith [S.G0])
  have det : 0 < J * d + c * i := add_pos (mul_pos J0 S.d0) (mul_pos S.c0 S.i0)
  have es0 : s0' = s0 := by
    have h : (J * d + c * i) * (s0' - s0) = 0 := by linear_combination i * A2 - i * S.e1 - J * B2 + J * S.e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left det.ne')
  have eH : H' = H := by
    have h : J * (H' - H) = 0 := by linear_combination A2 - S.e1 - c * es0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
  rw [es0, eH] at Vs
  have a1 : 1 < a := by
    have h : 0 < (a - 1) * R' := lt_trans (sub_pos.2 S.mb) nR
    exact sub_pos.1 (pos_of_mul_pos_left h (one_pos.trans R1).le)
  have s0lt : s0 < 1 := Vs.s01
  have am0 : 0 < a - m := by linarith [S.mb', S.b1]
  have ev := R.ev
  have vA : x 0 - x 3 = view x J c k := R.hA
  -- the face `126` at `e`
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (N + m - a) / b := ⟨_, rfl⟩
  have eN : N = a - m + b * v := by
    rw [hv, mul_div_cancel₀ _ S.b0.ne']; ring
  have vZ : J * (a - m + b * v) + c * v + k < 1 := by
    obtain ⟨q, q0, hq⟩ := Vs.v1
    have h1 : ⟪V 1, x 0 - x 6⟫ < 0 := off R.b1 0 6
    have g : x 6 - x 3 = view x 0 0 1 := by simp [view]
    rw [← sub_sub_sub_cancel_right (x 0) (x 6) (x 3), inner_sub_right, vA, g, hq, hq, ← hv] at h1
    have := lt_of_mul_lt_mul_left (sub_neg.1 h1) q0.le
    rw [← eN]; linarith
  have Lv : (i * b - d) * v = 1 - f - i * (a - m) := by
    have h : (i * b - d) * v - (1 - f - i * (a - m)) = 0 := by
      obtain ⟨q, q0, hq⟩ := Vs.v1
      have h1 : ⟪V 1, x 1 - x 6⟫ = 0 := on R.b1 1 6
      have g : x 6 - x 3 = view x 0 0 1 := by simp [view]
      have vB : x 1 - x 3 = view x i (-d) f := by
        rw [R.hB, view, neg_smul, ← sub_eq_add_neg]
      rw [← sub_sub_sub_cancel_right (x 1) (x 6) (x 3), inner_sub_right, vB, g, hq, hq, ← hv] at h1
      have h2 := mul_left_cancel₀ q0.ne' (sub_eq_zero.1 h1)
      rw [eN] at h2
      linear_combination h2
    linarith
  -- the view along the edge from `2` to `6`
  obtain ⟨W, hW⟩ : ∃ W : ℝ³, W = x 6 - x 2 := ⟨_, rfl⟩
  have aW : a • W = view x (-1) b (a - m) := by
    have h : x 6 - x 2 = (x 6 - x 3) - (x 2 - x 3) := by rw [sub_sub_sub_cancel_right]
    rw [hW, h, smul_sub, view, R.hm]
    module
  have atW : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) →
      ∃ t : ℝ, 0 < t ∧ ⟪n, W⟫ = t * g (-1) b (a - m) := fun {n g} ⟨t, t0, h⟩ => by
    refine ⟨t / a, div_pos t0 S.a0, ?_⟩
    have e : a * ⟪n, W⟫ = t * g (-1) b (a - m) := by rw [← real_inner_smul_right, aW, h]
    rw [div_mul_eq_mul_div, eq_div_iff S.a0.ne', ← e, mul_comm]
  have sneg : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) →
      g (-1) b (a - m) < 0 → ⟪n, W⟫ < 0 := fun h q => by
    obtain ⟨t, t0, e⟩ := atW h
    rw [e]; exact mul_neg_of_pos_of_neg t0 q
  have V0W : 0 < ⟪V 0, W⟫ := hW ▸ off' R.b0 6 2
  have W0 : W ≠ 0 := fun h => by
    rw [h, inner_zero_right] at V0W
    exact lt_irrefl _ V0W
  have U0W : ⟪U 0, W⟫ < 0 := by
    refine sneg (g := fun vp ve vg => R' * vp + s1 * ve + vg) Vs.u0 ?_
    have eR : (1 - J) * R' - k = c * s1 := by
      have h : (1 - i) * ((1 - J) * R' - k - c * s1) = 0 := by linear_combination (1 - J) * hR' - S.es
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
    have J1 : 0 < 1 - J := sub_pos.2 S.J1
    have : 0 < (1 - J) * (R' - (a - m) - b * s1) := by
      have e : (1 - J) * (R' - (a - m) - b * s1) = (k + c * s1) - (1 - J) * (a - m + b * s1) := by linear_combination eR
      rw [e]; exact sub_pos.2 S.u0Q
    have := pos_of_mul_pos_right this J1.le
    linarith
  have U1W : ⟪U 1, W⟫ < 0 := by
    refine sneg (g := fun vp ve vg => vp + (m * G + 1 - a) / b * ve + G * vg) Vs.u1 ?_
    have e : -1 + (m * G + 1 - a) / b * b + G * (a - m) = a * (G - 1) := by rw [div_mul_cancel₀ _ S.b0.ne']; ring
    rw [e]
    exact mul_neg_of_pos_of_neg S.a0 (sub_neg.2 Vs.G1)
  have U2W : ⟪U 2, W⟫ < 0 := by
    refine sneg (g := fun _ ve vg => -(m / b) * ve - vg) Vs.u2 ?_
    rw [neg_mul, div_mul_cancel₀ _ S.b0.ne']; linarith [S.a0]
  have U3W : ⟪U 3, W⟫ < 0 := sneg (g := fun _ _ vg => -vg) Vs.u3 (by linarith)
  have V1W : ⟪V 1, W⟫ = 0 := hW ▸ on R.b1 6 2
  have V2W : ⟪V 2, W⟫ = 0 := hW ▸ on R.b2 6 2
  have V3W : 0 < ⟪V 3, W⟫ := hW ▸ off' R.b3 6 2
  have V4W : 0 < ⟪V 4, W⟫ := hW ▸ off' R.b4 6 2
  -- the heights in a face plane, in the order `C D E A B Q P`
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 7 → Fin 7, σ = ![2, 3, 4, 0, 1, 6, 5] := ⟨_, rfl⟩
  have img : (univ.image fun j => (LinearEquiv.refl ℝ ℝ³) (x (σ j))) = univ.image x := by
    have sj : univ.image σ = univ := by rw [hσ]; decide
    conv_rhs => rw [← sj, image_image]
    rfl
  have at0 : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ} (vp ve vg : ℝ), (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) →
      g vp ve vg < 0 → ⟪n, view x vp ve vg⟫ < 0 := fun vp ve vg ⟨t, t0, h⟩ q => by
    rw [h]; exact mul_neg_of_pos_of_neg t0 q
  have at1 : ∀ {n : ℝ³} {g : ℝ → ℝ → ℝ → ℝ} (vp ve vg : ℝ), (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * g vp ve vg) →
      0 < g vp ve vg → 0 < ⟪n, view x vp ve vg⟫ := fun vp ve vg ⟨t, t0, h⟩ q => by
    rw [h]; exact mul_pos t0 q
  have heights := by
    have Δ := R.pos.2.2.2.2.2.2.2
    refine MinimalityExtra.heightsInTheViewsInAFacePlane (fun j => x (σ j)) ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1] s1
      (normal_comp R.b2 σ (by rw [hσ]; decide)) (normal_comp R.b3 σ (by rw [hσ]; decide)) (normal_comp R.b4 σ (by rw [hσ]; decide))
      (normal_comp R.b0 σ (by rw [hσ]; decide)) (normal_comp R.b1 σ (by rw [hσ]; decide)) (normal_comp R.a2 σ (by rw [hσ]; decide))
      (normal_comp R.a3 σ (by rw [hσ]; decide)) (normal_comp R.a4 σ (by rw [hσ]; decide)) (normal_comp R.a0 σ (by rw [hσ]; decide))
      (normal_comp R.a1 σ (by rw [hσ]; decide)) ?_ ?_ S.s10 ?_ ?_ ?_ ?_ ?_ (LinearEquiv.refl ℝ ℝ³) (img ▸ hL)
    all_goals simp only [hσ, Matrix.cons_val]
    · have e : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3)
          = c * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ^ 2 := by
        rw [R.hA]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; exact mul_pos S.c0 (sq_pos_of_ne_zero Δ)
    · have e : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3)
          = -(d * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ^ 2) := by
        rw [R.hB]; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; exact neg_neg_of_pos (mul_pos S.d0 (sq_pos_of_ne_zero Δ))
    · rw [show s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) s1 by simp [view]; module]
      obtain ⟨q, -, h⟩ := Vs.u0
      rw [h]; ring
    · rw [show s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) s1 by simp [view]; module]
      exact at0 (g := fun vp ve vg => H * vp + s0 * ve + vg) _ _ _ Vs.v0 (by linarith [S.s01])
    · rw [show s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) s1 by simp [view]; module]
      refine at1 (g := fun vp ve vg => N * vp + (N + m - a) / b * ve + vg) _ _ _ Vs.v1 ?_
      have h1 := S.v1
      rw [← Lv] at h1
      have := lt_of_mul_lt_mul_left h1 (sub_pos.2 S.di).le
      rw [← hv]; linarith
    · rw [show s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) s1 by simp [view]; module]
      refine at1 (g := fun _ ve vg => -(m / b) * ve - vg) _ _ _ Vs.u2 ?_
      have : s1 < m / b := by rw [lt_div_iff₀ S.b0, mul_comm]; exact S.mb
      linarith
    · rw [show x 3 - x 6 = view x 0 0 (-1) by simp [view]]
      exact at0 (g := fun vp ve vg => R' * vp + s1 * ve + vg) _ _ _ Vs.u0 (by norm_num)
  obtain ⟨k1, -, k3⟩ := heights
  have U1g : ⟪U 1, x 3 - x 6⟫ < 0 := by
    rw [show x 3 - x 6 = view x 0 0 (-1) by simp [view]]
    exact at0 (g := fun vp ve vg => vp + (m * G + 1 - a) / b * ve + G * vg) _ _ _ Vs.u1 (by linarith)
  have eg : 0 < ⟪x 4 - x 3, x 6 - x 3⟫ := by
    simp only [hσ, Matrix.cons_val, LinearEquiv.refl_apply, inner_sub_left, real_inner_smul_left] at k1
    have gg : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
      refine real_inner_self_pos.2 fun h => ?_
      have : 0 < ⟪V 0, x 6 - x 3⟫ := off' R.b0 6 3
      rw [h, inner_zero_right] at this
      exact lt_irrefl _ this
    have := mul_pos S.s10 gg
    simp only [inner_sub_left] at this ⊢
    linarith
  have Cg : 0 ≤ ⟪x 2 - x 5, x 6 - x 3⟫ := by
    have h := (k3 (by simp only [hσ, Matrix.cons_val]; exact U1g)).2.1
    simpa only [hσ, Matrix.cons_val, LinearEquiv.refl_apply] using h
  -- the tilt `g - η p`
  obtain ⟨η, η0, ηN, ηe⟩ : ∃ η : ℝ, 0 < η ∧ 0 < 1 - N * η ∧ 0 < ⟪x 4 - x 3, x 6 - x 3⟫ - η * ⟪x 4 - x 3, x 5 - x 3⟫ := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ⟪x 4 - x 3, x 5 - x 3⟫ := ⟨_, rfl⟩
    rw [← hq]
    have n1 : 0 < 1 + |N| := by positivity
    have n2 : 0 < 1 + |q| := by positivity
    have ev1 := ev_pos (fun η => 1 - N * η) (by fun_prop) (by simp)
    have ev2 := ev_pos (fun η => ⟪x 4 - x 3, x 6 - x 3⟫ - η * q) (by fun_prop) (by simpa using eg)
    obtain ⟨η, h1, h2, h3⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioi (0 : ℝ)) (ev1.and ev2)).exists
    exact ⟨η, h1, h2, h3⟩
  have D : Data x U V W η :=
    { w0 := W0, U0 := U0W, U1 := U1W, U2 := U2W, U3 := U3W, V0 := V0W, V1 := V1W, V2 := V2W, V3 := V3W, V4 := V4W
      t1 := at1 (g := fun vp ve vg => N * vp + (N + m - a) / b * ve + vg) _ _ _ Vs.v1 (by linarith)
      t2 := at1 (g := fun vp ve _ => -vp - ve / b) _ _ _ Vs.v2 (by simpa using η0) }
  -- the heights along `W`
  obtain ⟨x', hx⟩ : ∃ q : ℝ, q = ⟪W, x 5 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ q : ℝ, q = ⟪W, x 4 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ q : ℝ, q = ⟪W, x 6 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ q : ℝ, q = ⟪W, x 2 - x 3⟫ := ⟨_, rfl⟩
  have hA' : ⟪W, x 0 - x 3⟫ = J * x' + c * y + k * t := by rw [hx, hy, ht']; exact (ev W).2.1
  have hB' : ⟪W, x 1 - x 3⟫ = i * x' - d * y + f * t := by rw [hx, hy, ht']; exact (ev W).2.2
  have e : a * h = x' - b * y + m * t := by
    have q := (ev W).1
    rw [← hx, ← hy, ← ht', ← hh] at q
    linarith
  have ht : h < t := by
    have q : ⟪W, W⟫ = t - h := by
      rw [ht', hh, ← inner_sub_right, sub_sub_sub_cancel_right, ← hW]
    have := real_inner_self_pos.2 W0
    linarith
  have heightsAt : ∀ j0 : Fin 7, (fun j => ⟪W, x (![j0, 3, 4, 0, 1] j) - x 3⟫)
      = ![⟪W, x j0 - x 3⟫, 0, y, J * x' + c * y + k * t, i * x' - d * y + f * t] := by
    intro j0
    funext j
    fin_cases j <;> simp [← hy, hA', hB']
  have noC : ¬ TwoFaces.UnimodalOutline ![h, 0, y, J * x' + c * y + k * t, i * x' - d * y + f * t] := fun one => by
    have U4 : ⟪U 4, W⟫ < 0 ∨ ⟪U 4, W⟫ = 0 ∧ ⟪U 4, view x (-η) 0 1⟫ < 0 := by
      obtain ⟨q, q0, hq⟩ := atW (g := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) Vs.u4
      have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg S.F0 S.k0.le
      have p := mul_nonpos_of_nonpos_of_nonneg F0 am0.le
      have le : -1 + b + (1 - J - c) / k * (a - m) ≤ 0 := by linarith [S.b1]
      rcases le.lt_or_eq with l | l
      · exact .inl (hq ▸ mul_neg_of_pos_of_neg q0 l)
      · have F : (1 - J - c) / k = 0 := by
          refine le_antisymm F0 (nonneg_of_mul_nonneg_left (b := a - m) ?_ am0)
          linarith [S.b1]
        refine .inr ⟨by rw [hq, l, mul_zero], ?_⟩
        exact at0 (g := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) _ _ _ Vs.u4 (by rw [F]; linarith)
    refine hL (peak (by decide) (near_C R D U4) ?_)
    rw [heightsAt 2, ← hh]; exact one
  -- the rows of the views next to `p - b e + u g`
  have rows : ∀ (l u : ℝ → ℝ) (u0 : ℝ), Continuous l → Continuous u → l 0 = 1 → u 0 = u0 → m ≤ u0 →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 < l ε ∧ m < u ε ∧ 0 < l ε - b + (1 - J - c) / k * u ε ∧ 0 < (1 - c - k) / J * l ε - b + u ε) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪x 6 - x 2, view x (l ε) (-b) (u ε)⟫ ∧ 0 < ⟪x 5 - x 2, view x (l ε) (-b) (u ε)⟫ := by
    intro l u u0 cl cu l0 u00 mu ev'
    filter_upwards [ev',
      ev_pos (fun ε => N * (l ε - 1) + a + u ε - m) (by fun_prop) (by rw [l0, u00, sub_self, mul_zero, zero_add]; linarith),
      ev_pos (fun ε => l ε + u ε - b) (by fun_prop) (by rw [l0, u00]; linarith [S.m0, S.b1])] with ε ⟨l1, um, h4, h9⟩ h6 lub
    have q := rises R Vs S.a0 S.b0 S.m0 (by linarith [S.mb']) G0 l1 um h4 h9 h6 lub
    have ne : ∀ j : Fin 7, j = 5 ∨ j = 6 → x j - x 2 ≠ 0 := fun j hj h => by
      rcases hj with rfl | rfl
      · have : 0 < ⟪U 0, x 5 - x 2⟫ := off' R.a0 5 2
        rw [h, inner_zero_right] at this
        exact lt_irrefl _ this
      · exact W0 (hW.trans h)
    exact ⟨q.1.pos hL (ne 6 (.inr rfl)), q.2.pos hL (ne 5 (.inl rfl))⟩
  have lim : ∀ (g : ℝ → ℝ) (q : ℝ), Continuous g → g 0 = q → (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε) → 0 ≤ q := fun g q cg g0 h =>
    ge_of_tendsto (g0 ▸ (cg.tendsto 0).mono_left nhdsWithin_le_nhds) (h.mono fun _ => le_of_lt)
  have Wv : ∀ l u : ℝ, ⟪x 6 - x 2, view x l (-b) u⟫ = l * x' - b * y + u * t := fun l u => by
    rw [← hW, inner_view, ← hx, ← hy, ← ht']; ring
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = (1 - c - k) / J := ⟨_, rfl⟩
  have JI : J * I = 1 - c - k := by rw [hI, mul_div_cancel₀ _ J0.ne']
  have I1 : I < 1 := by
    refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
    have : c * s1 ≤ c * 1 := mul_le_mul_of_nonneg_left S.s11.le S.c0.le
    linarith [S.R1]
  -- the usual side
  have usualRows : 1 - c - k ≤ J * (b - m) → 0 ≤ J * (x' - b * y) + (b * J - (1 - c - k)) * t ∧
      (b * J + c = 1 → J * (x' - b * y) + (b * J - (1 - c - k)) * t = 0 → (1 - c - k) * t ≤ J * x') := by
    intro s
    obtain ⟨u0, hu0⟩ : ∃ q : ℝ, q = b - I := ⟨_, rfl⟩
    have mu : m ≤ u0 := by
      refine le_of_mul_le_mul_left (a := J) ?_ J0
      rw [hu0]; linarith
    have erow : J * (x' - b * y) + (b * J - (1 - c - k)) * t = J * (x' - b * y + u0 * t) := by
      rw [hu0]; linear_combination t * JI
    rw [erow]
    rcases S.M1.lt_or_eq with M | M
    · obtain ⟨K, hK⟩ : ∃ q : ℝ, q = |I| + 1 := ⟨_, rfl⟩
      have K0 : 0 < K := by rw [hK]; positivity
      have IK : 0 < I + K := by rw [hK]; linarith [neg_abs_le I]
      have U4 : 0 < 1 - b + (1 - J - c) / k * u0 := by
        refine pos_of_mul_pos_right (a := k * J) ?_ (mul_pos S.k0 J0).le
        have e4 : k * J * (1 - b + (1 - J - c) / k * u0) = (1 - (b * J + c)) * (J + c + k - 1) := by
          have : k * J * (1 - b + (1 - J - c) / k * u0) = k * J * (1 - b) + J * (1 - J - c) * u0 := by
            have := S.k0.ne'
            field_simp
          rw [this, hu0]; linear_combination (-(1 - J - c)) * JI
        rw [e4]
        exact mul_pos (sub_pos.2 M) (by
          have : c * s1 ≤ c * 1 := mul_le_mul_of_nonneg_left S.s11.le S.c0.le
          linarith [S.R1])
      have r := rows (fun ε => 1 + ε) (fun ε => u0 + K * ε) u0 (by fun_prop) (by fun_prop) (by simp) (by simp) mu (by
        filter_upwards [self_mem_nhdsWithin, ev_pos (fun ε => 1 + ε - b + (1 - J - c) / k * (u0 + K * ε)) (by fun_prop) (by simpa using U4)]
          with ε (ε0 : 0 < ε) h4
        have Kε := mul_pos K0 ε0
        refine ⟨by linarith, by linarith, h4, ?_⟩
        rw [← hI]
        have := mul_pos IK ε0
        linear_combination this - hu0)
      have row : 0 ≤ x' - b * y + u0 * t := by
        refine lim (fun ε => (1 + ε) * x' - b * y + (u0 + K * ε) * t) _ (by fun_prop) (by simp) (r.mono fun ε q => ?_)
        rw [← Wv]; exact q.1
      exact ⟨mul_nonneg J0.le row, fun M1 => absurd M1 M.ne⟩
    · have um : m < u0 := by
        refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
        rw [hu0]; linarith [S.K0]
      have FI : 0 < 1 - (1 - J - c) / k * I := by
        refine pos_of_mul_pos_right (a := k * J) ?_ (mul_pos S.k0 J0).le
        have e4 : k * J * (1 - (1 - J - c) / k * I) = (1 - c) * (J + c + k - 1) := by
          have : k * J * (1 - (1 - J - c) / k * I) = k * J - (1 - J - c) * (J * I) := by
            have := S.k0.ne'
            field_simp
          rw [this, JI]; ring
        rw [e4]
        exact mul_pos (by linarith [mul_pos S.b0 J0]) (by
          have : c * s1 ≤ c * 1 := mul_le_mul_of_nonneg_left S.s11.le S.c0.le
          linarith [S.R1])
      have base : 1 - b + (1 - J - c) / k * u0 = 0 := by
        have h1 : J * (1 - J - c) * u0 = -(k * J * (1 - b)) := by
          have eb : b * J = 1 - c := by linarith
          rw [hu0]; linear_combination (-(1 - J - c)) * JI + (1 - J - c - k) * eb
        have h2 : k * J * (1 - b + (1 - J - c) / k * u0) = k * J * (1 - b) + J * (1 - J - c) * u0 := by
          have := S.k0.ne'
          field_simp
        rw [h1, add_neg_cancel] at h2
        exact (mul_eq_zero.1 h2).resolve_left (mul_pos S.k0 J0).ne'
      have r := rows (fun ε => 1 + ε) (fun ε => u0 - I * ε + ε ^ 2) u0 (by fun_prop) (by fun_prop) (by simp) (by simp) um.le (by
        filter_upwards [self_mem_nhdsWithin, ev_pos (fun ε => u0 - I * ε + ε ^ 2 - m) (by fun_prop) (by simpa using um),
          ev_pos (fun ε => 1 - (1 - J - c) / k * I + (1 - J - c) / k * ε) (by fun_prop) (by simpa using FI)]
          with ε (ε0 : 0 < ε) h2 h4
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · have := mul_pos ε0 h4
          linear_combination this - base
        · rw [← hI]
          have := pow_pos ε0 2
          linear_combination this - hu0)
      have r' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 + ε) * x' - b * y + (u0 - I * ε + ε ^ 2) * t := r.mono fun ε q => by
        rw [← Wv]; exact q.1
      have row : 0 ≤ x' - b * y + u0 * t := lim _ _ (by fun_prop) (by simp) r'
      refine ⟨mul_nonneg J0.le row, fun _ z => ?_⟩
      have z' : x' - b * y + u0 * t = 0 := (mul_eq_zero.1 z).resolve_left J0.ne'
      have : 0 ≤ x' - I * t := by
        refine lim (fun ε => x' - I * t + ε * t) _ (by fun_prop) (by simp) ?_
        filter_upwards [self_mem_nhdsWithin, r'] with ε (ε0 : 0 < ε) q
        refine pos_of_mul_pos_right (a := ε) ?_ ε0.le
        linear_combination q + z'
      have := mul_nonneg J0.le this
      rw [← JI]; linear_combination this
  -- the end
  have side1 : 1 - c - k ≤ J * (b - m) → 0 ≤ y → J * x' + c * y + k * t ≤ y → J * x' + c * y + k * t ≤ i * x' - d * y + f * t → 0 ≤ t → False :=
    fun s y0 hAy hAB t0 => usual S s0lt e ht y0 hAy hAB t0 (usualRows s).1 (usualRows s).2
  have side2 : J * (b - m) < 1 - c - k → b * J + c < 1 → m * (1 - c) < b * k → J * x' + c * y + k * t ≤ y → False := by
    intro s w2 w3 hAy
    have Ib : b - m < I := by
      refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
      rw [JI]; exact s
    have U4 : 0 < 1 - b + (1 - J - c) / k * m := by
      refine pos_of_mul_pos_right (a := k) ?_ S.k0.le
      have e4 : k * (1 - b + (1 - J - c) / k * m) = k - b * k + (1 - J - c) * m := by
        have := S.k0.ne'
        field_simp
      rw [e4]
      have e5 : k * (b - m) - I * (k * b - (1 - J - c) * m) = (1 - I) * (k * b - (1 - c) * m) := by
        linear_combination (-m) * JI
      have p := mul_pos (sub_pos.2 I1) (show 0 < k * b - (1 - c) * m by linarith)
      have bm : 0 < b - m := sub_pos.2 S.mb'
      rcases le_or_gt 0 (k * b - (1 - J - c) * m) with q | q
      · have h1 := mul_le_mul_of_nonneg_right Ib.le q
        have h2 : (b - m) * (k * b - (1 - J - c) * m) < (b - m) * k := by linarith
        have := lt_of_mul_lt_mul_left h2 bm.le
        linarith
      · linarith [S.k0]
    have r := rows (fun ε => 1 + ε) (fun ε => m + ε) m (by fun_prop) (by fun_prop) (by simp) (by simp) le_rfl (by
      filter_upwards [self_mem_nhdsWithin, ev_pos (fun ε => 1 + ε - b + (1 - J - c) / k * (m + ε)) (by fun_prop) (by simpa using U4),
        ev_pos (fun ε => I * (1 + ε) - b + (m + ε)) (by fun_prop) (by simp; linarith)] with ε (ε0 : 0 < ε) h4 h9
      exact ⟨by linarith, by linarith, h4, hI ▸ h9⟩)
    have aC : view x 1 (-b) m = a • (x 2 - x 3) := by
      rw [view, R.hm]; module
    have h0 : 0 ≤ h := by
      have q : 0 ≤ ⟪x 6 - x 2, view x 1 (-b) m⟫ := by
        refine lim (fun ε => ⟪x 6 - x 2, view x (1 + ε) (-b) (m + ε)⟫) _ (by unfold view; fun_prop) (by simp) (r.mono fun ε q => q.1)
      rw [aC, real_inner_smul_right, ← hW, ← hh] at q
      exact nonneg_of_mul_nonneg_right q S.a0
    have xh : x' ≤ h := by
      have q : 0 ≤ ⟪x 5 - x 2, view x 1 (-b) m⟫ := by
        refine lim (fun ε => ⟪x 5 - x 2, view x (1 + ε) (-b) (m + ε)⟫) _ (by unfold view; fun_prop) (by simp) (r.mono fun ε q => q.2)
      rw [aC, real_inner_smul_right] at q
      have q' := nonneg_of_mul_nonneg_right q S.a0
      have e1 : x' - h = ⟪x 6 - x 3, x 5 - x 2⟫ - ⟪x 5 - x 2, x 2 - x 3⟫ := by
        have s1 : x' - h = ⟪W, x 5 - x 2⟫ := by
          rw [hx, hh, ← inner_sub_right, sub_sub_sub_cancel_right]
        have s2 : W = (x 6 - x 3) - (x 2 - x 3) := by rw [sub_sub_sub_cancel_right]; exact hW
        rw [s1, s2, inner_sub_left, real_inner_comm (x 5 - x 2) (x 2 - x 3)]
      have e2 : ⟪x 6 - x 3, x 5 - x 2⟫ = -⟪x 2 - x 5, x 6 - x 3⟫ := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      linarith
    exact wrong S a1 w2 w3 e ht h0 xh hAy
  by_cases U4 : ⟪U 4, W⟫ < 0
  · have noQ : ¬ TwoFaces.UnimodalOutline ![t, 0, y, J * x' + c * y + k * t, i * x' - d * y + f * t] := fun one => by
      refine hL (peak (by decide) (near_Q R D U4) ?_)
      rw [heightsAt 6, ← ht']; exact one
    obtain ⟨y0, hAy, hAB, t0⟩ := two_peaks S Lv vZ a1 s0lt e ht ((EdgeRow.twoPeaks_iff ht).2 ⟨noC, noQ⟩)
    rcases S.side with s | ⟨s, w2, w3⟩
    · exact side1 s y0 hAy hAB t0
    · exact side2 s w2 w3 hAy
  · obtain ⟨q, q0, hq⟩ := atW (g := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) Vs.u4
    have F0 : (1 - J - c) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg S.F0 S.k0.le
    have p := mul_nonpos_of_nonpos_of_nonneg F0 am0.le
    have z : -1 + b + (1 - J - c) / k * (a - m) = 0 := by
      refine le_antisymm (by linarith [S.b1]) ?_
      by_contra! l
      exact U4 (hq ▸ mul_neg_of_pos_of_neg q0 l)
    have b1 : b = 1 := le_antisymm S.b1 (by linarith)
    have F : (1 - J - c) / k = 0 := by
      refine le_antisymm F0 (nonneg_of_mul_nonneg_left (b := a - m) ?_ am0)
      linarith [S.b1]
    have Jc : J + c = 1 := by
      have := (div_eq_zero_iff.1 F).resolve_right S.k0.ne'
      linarith
    have U4z : ⟪U 4, W⟫ = 0 := by rw [hq, z, mul_zero]
    have s : 1 - c - k ≤ J * (b - m) := by
      rcases S.side with s | ⟨-, w2, -⟩
      · exact s
      · rw [b1, one_mul] at w2; linarith
    obtain ⟨xy, y0, t0, AB⟩ := boundary S Lv vZ a1 s0lt e ht b1 Jc (usualRows s).1 (usualRows s).2 noC
    have inn : ∀ j l : Fin 7, ⟪x j - x l, W⟫ = ⟪W, x j - x 3⟫ - ⟪W, x l - x 3⟫ := fun j l => by
      rw [real_inner_comm, ← inner_sub_right, sub_sub_sub_cancel_right]
    have gη : view x (-η) 0 1 = (x 6 - x 3) - η • (x 5 - x 3) := by
      rw [view]; module
    refine hL (hexagon R D U4z (at0 (g := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) _ _ _ Vs.u4 (by rw [F]; linarith)) ?_ ?_ ?_ ?_ ?_)
    · rw [inn, sub_self, inner_zero_right, ← hy]; linarith
    · rw [gη, show x 3 - x 4 = -(x 4 - x 3) by rw [neg_sub], inner_neg_left, inner_sub_right, real_inner_smul_right]
      linarith
    · rw [inn, ← hx, ← hy]; linarith
    · rw [inn, hA', hB']; linarith
    · rw [inn, sub_self, inner_zero_right, ← ht']; linarith

end EdgeToTheOtherApex

end MinimalityExtra

namespace MinimalityExtra

namespace EdgeToTheOtherApex

/-! ## An example: the hypotheses can be satisfied -/

private noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[3/5, 2/5, 3/5], !₂[2/5, -1/5, 1], !₂[5/6, -2/3, 1/3], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

private noncomputable def exU : Fin 5 → ℝ³ := ![!₂[13/25, 1/25, 8/25], !₂[3/5, 1/30, 11/30], !₂[0, -1/3, -2/3], !₂[0, 0, -1], !₂[3/5, 3/5, 0]]

private noncomputable def exV : Fin 5 → ℝ³ := ![!₂[2/25, 4/25, 7/25], !₂[-2/15, -4/15, 1/10], !₂[-2/3, -5/6, 0], !₂[-1, 0, 0], !₂[0, 3/5, 3/5]]

private theorem outer_of_values {t : Finset (Fin 7)} {n : ℝ³} (v : ℝ) (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

private theorem ex_ring : StoppedWall.Ring exX exU exV (6/5) (4/5) (2/5) (2/5) (1/5) 1 (3/5) (2/5) (3/5) where
  a0 := outer_of_values (13/25) fun j => by fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  a1 := outer_of_values (3/5) fun j => by fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  a2 := outer_of_values 0 fun j => by fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  a3 := outer_of_values 0 fun j => by fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  a4 := outer_of_values (3/5) fun j => by fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  b0 := outer_of_values (7/25) fun j => by fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  b1 := outer_of_values (1/10) fun j => by fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  b2 := outer_of_values 0 fun j => by fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  b3 := outer_of_values 0 fun j => by fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  b4 := outer_of_values (3/5) fun j => by fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  hm := by ext l; fin_cases l <;> norm_num [exX]
  hA := by ext l; fin_cases l <;> norm_num [exX]
  hB := by ext l; fin_cases l <;> norm_num [exX]
  c0 := by norm_num
  d0 := by norm_num
  iJ := by norm_num
  J1 := by norm_num

private theorem ex_shape : Shape (6/5) (4/5) (2/5) (2/5) (1/5) 1 (3/5) (2/5) (3/5) (2/7) (4/7) (1/8) := by
  constructor <;> norm_num

private theorem ex_isLocallyRupert : IsLocallyRupert (univ.image exX) := isLocallyRupert_of_shape ex_ring ex_shape

end EdgeToTheOtherApex

end MinimalityExtra
