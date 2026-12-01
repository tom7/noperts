module

public import Minimality.Type24OffOB1All25

/-!
# Type 24 off-`OB1`: the tie-free wall closer (job WALL-LEAN, Carbon A118 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A118 CHECK).  Generalizes the A116 closer `a1t_lexAny` (Type24OffOB1SpineA1T) from the
tie locus to the whole wall `a5 = 1 < a4` (frame at vertex `1`, `x3 = x0 + s e4 + t e5`, `a_v = oblX0 x v`, ...):

* `A1WBase x s t`: the wall data `h5 : a5 = 1`, `h4 : 1 < a4`, `s, t > 0`, `s + t > 1`, the decomposition and the brackets
  `B1 : a4 c3 < a3 c4`, `B3 : a4 b5 > b4`, `B4 : c4 > a4 c5`.  No `s ≤ 1` field: `a1w_s_lt_one` derives `s < 1`
  from `B1` and `B4` (`(1 - s) c4 - t a4 c5 > 0`).
* `a1w_w6`: the view `W6 = (x1 - x6, x0 - x1, x2 - x1)` closes when `G02 ≤ 0`, `G26 ≤ 0`, off `OB1`, WITHOUT a tie: the
  `g6`-depths `r_u = <x_u - x1, g6>` satisfy A118's identities `I1` (`r3 < max (r2, r4)`, `a1w_I1`), `I2`
  (`r2 ≤ r5 → r5 < r3`, `a1w_I2`), `I3` (`r5 < r0 → r3 < max (r4, r5)`, `a1w_I3`), which replace the (false off the tie)
  A116 ordering `r0 < r5 < min (r3, r4)`.
* `a1w_lexAny`: `W2` (`a1t_w2`, unchanged) or `W6` closes the wall; `a1w_lexAny_mirror` the `a4 = 1 < a5` wall (via `sym24`).
* `resWallZ_single_lexAny`: every `a5 = 1` or `a4 = 1` disjunct of `ResWallZ` (the double wall `a4 = a5 = 1` excluded)
  is closed.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell
  Minimality.T24.ViewGen Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The wall data `a5 = 1 < a4` (the region of `A1TBase` without the field `s ≤ 1`). -/
structure A1WBase (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)
  hs : 0 < s
  ht : 0 < t
  hst : 1 < s + t
  h5 : oblX0 x 5 = 1
  h4 : 1 < oblX0 x 4
  b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0
  b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4
  b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5

/-- Coordinates of `x 3` from the decomposition (as `a1t_coords`, without `s ≤ 1`). -/
theorem a1w_coords {s t : ℝ} (L : A1WBase x s t) :
    oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) ∧ oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧
      oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have hD := det24_ne_of_oblX0_eq_one L.h5
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [L.hdec]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hb := Type24.oblX2_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX6_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0, L.h5] at ha
  rw [Type24.oblX2_zero] at hb
  rw [Type24.oblX6_zero] at hc
  exact ⟨by rw [ha]; ring, by rw [hb]; ring, by rw [hc]; ring⟩

/-- **`s < 1` on the wall**: from `B1` and `B4` at `a5 = 1`: `(1 - s) c4 - t a4 c5 > 0`. -/
theorem a1w_s_lt_one {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1WBase x s t) : s < 1 := by
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  obtain ⟨ha3, -, hc3⟩ := a1w_coords L
  have b1 := L.b1
  rw [ha3, hc3] at b1
  by_contra hh
  push Not at hh
  nlinarith [mul_pos (mul_pos L.ht (by linarith [L.h4] : 0 < oblX0 x 4)) hc5,
    mul_nonneg (sub_nonneg.2 hh) hc4.le]

/-- The wall data give `A1TBase` (the tie-locus structure), `s ≤ 1` derived. -/
theorem A1WBase.toBase {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1WBase x s t) : A1TBase x s t :=
  { hdec := L.hdec, hs := L.hs, ht := L.ht, hst := L.hst, hs1 := (a1w_s_lt_one F L).le, h5 := L.h5,
    h4 := L.h4, b1 := L.b1, b3 := L.b3, b4 := L.b4 }

/-- Facet `236`: `a3 (b4 + c4 - 1) < a4 (b3 + c3 - 1)` (`f7 x4 < 0`). -/
theorem a1w_f7 (F : S0xFac 9 s0x_S24 x) (hs : 0 < oblX0 x 3) :
    oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) < oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) := by
  have e3 := fac_eval F 7 3
  have e4 := fac_eval F 7 4
  have n1 := F.neg 7 1 (by decide)
  have n4 := F.neg 7 4 (by decide)
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  have key : oblX0 x 3 * F.f 7 (x 4) = (-F.f 7 (x 1)) *
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) := by
    linear_combination oblX0 x 3 * e4 - oblX0 x 4 * e3
  by_contra hh
  push Not at hh
  have h1 : 0 ≤ (-F.f 7 (x 1)) *
      (oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1)) :=
    mul_nonneg (neg_pos.2 n1).le (sub_nonneg.2 hh)
  rw [← key] at h1
  nlinarith [mul_pos hs (neg_pos.2 n4)]

/-- Facet `235`: `(c3 - a3 c5) (f6 x6 - f6 x1) = (a3 (b5 - 1) - (b3 - 1)) (-f6 x1)` on `a5 = 1`. -/
theorem a1w_f6 (F : S0xFac 9 s0x_S24 x) (h5 : oblX0 x 5 = 1) :
    (oblX6 x 3 - oblX0 x 3 * oblX6 x 5) * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (oblX0 x 3 * (oblX2 x 5 - 1) - (oblX2 x 3 - 1)) * (-F.f 6 (x 1)) := by
  have e3 := fac_eval F 6 3
  have e5 := fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide), h5] at e5
  linear_combination (-1 : ℝ) * e3 + oblX0 x 3 * e5

/-! ### The three identities of A118 (pure) -/

/-- **I1**: `r3 < max (r2, r4)` (`r2 = G26`): `a3 (r3 - r4) + (1 - s)(a4 - 1)(r3 - r2) = C_X X + C_66 G66`, `C_X < C_66 < 0`. -/
theorem a1w_I1 {s t a3 b3 c3 a4 b4 c4 b5 c5 G06 G26 G66 r3 r4 : ℝ}
    (ha3 : a3 = 1 + s * (a4 - 1)) (hb3 : b3 = s * b4 + t * b5) (hc3 : c3 = s * c4 + t * c5)
    (hr3 : r3 = a3 * G06 + b3 * G26 + c3 * G66) (hr4 : r4 = a4 * G06 + b4 * G26 + c4 * G66)
    (hs1 : s < 1) (ha4 : 1 < a4) (hG26 : G26 ≤ 0) (hG66 : 0 < G66)
    (b1 : a4 * c3 - a3 * c4 < 0) (f7 : a3 * (b4 + c4 - 1) < a4 * (b3 + c3 - 1)) (hs0 : 0 < s) :
    r3 < G26 ∨ r3 < r4 := by
  by_contra hh
  push Not at hh
  obtain ⟨h1, h2⟩ := hh
  subst ha3 hb3 hc3 hr3 hr4
  have hC66 : t * a4 * c5 - (1 - s) * c4 < 0 := by linarith
  have hCX : (1 - s) * (a4 + b4 - 1) - t * a4 * b5 < t * a4 * c5 - (1 - s) * c4 := by linarith
  have e : (1 + s * (a4 - 1)) * ((1 + s * (a4 - 1)) * G06 + (s * b4 + t * b5) * G26 + (s * c4 + t * c5) * G66 -
        (a4 * G06 + b4 * G26 + c4 * G66)) +
      (1 - s) * (a4 - 1) * ((1 + s * (a4 - 1)) * G06 + (s * b4 + t * b5) * G26 + (s * c4 + t * c5) * G66 - G26) =
      ((1 - s) * (a4 + b4 - 1) - t * a4 * b5) * (-G26) + (t * a4 * c5 - (1 - s) * c4) * G66 := by
    ring
  have l1 : 0 ≤ (1 + s * (a4 - 1)) * ((1 + s * (a4 - 1)) * G06 + (s * b4 + t * b5) * G26 +
      (s * c4 + t * c5) * G66 - (a4 * G06 + b4 * G26 + c4 * G66)) :=
    mul_nonneg (by nlinarith [mul_pos hs0 (sub_pos.2 ha4)]) (by linarith)
  have l2 : 0 ≤ (1 - s) * (a4 - 1) * ((1 + s * (a4 - 1)) * G06 + (s * b4 + t * b5) * G26 +
      (s * c4 + t * c5) * G66 - G26) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs1.le) (sub_pos.2 ha4).le) (by linarith)
  have r1 : ((1 - s) * (a4 + b4 - 1) - t * a4 * b5) * (-G26) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (neg_nonneg.2 hG26)
  have r2 : (t * a4 * c5 - (1 - s) * c4) * G66 < 0 := mul_neg_of_neg_of_pos hC66 hG66
  linarith

/-- **I2**: `r2 ≤ r5 → r5 < r3` (`r2 = G26`, `r5 = G06 + b5 G26 + c5 G66`), from `Br ≥ 0` and `c3 > a3 c5`. -/
theorem a1w_I2 {a3 b3 c3 b5 c5 G06 G26 G66 r3 r5 : ℝ}
    (hr3 : r3 = a3 * G06 + b3 * G26 + c3 * G66) (hr5 : r5 = G06 + b5 * G26 + c5 * G66)
    (ha3 : 1 < a3) (hBr : 0 ≤ a3 * (b5 - 1) - (b3 - 1)) (hc : 0 < c3 - a3 * c5)
    (hG26 : G26 ≤ 0) (hG66 : 0 < G66) (h : G26 ≤ r5) : r5 < r3 := by
  have e : r3 - r5 = (a3 - 1) * (r5 - G26) + (a3 * (b5 - 1) - (b3 - 1)) * (-G26) + (c3 - a3 * c5) * G66 := by
    subst hr3 hr5; ring
  have l1 : 0 ≤ (a3 - 1) * (r5 - G26) := mul_nonneg (sub_nonneg.2 ha3.le) (sub_nonneg.2 h)
  have l2 : 0 ≤ (a3 * (b5 - 1) - (b3 - 1)) * (-G26) := mul_nonneg hBr (neg_nonneg.2 hG26)
  have l3 : 0 < (c3 - a3 * c5) * G66 := mul_pos hc hG66
  linarith

/-- **I3**: `r5 < r0 → r3 < max (r4, r5)`: `s (r3 - r4) + (1 - s)(r3 - r5) = (s + t - 1)(r5 - r0)`. -/
theorem a1w_I3 {s t a3 b3 c3 a4 b4 c4 b5 c5 G06 G26 G66 r3 r4 r5 : ℝ}
    (ha3 : a3 = 1 + s * (a4 - 1)) (hb3 : b3 = s * b4 + t * b5) (hc3 : c3 = s * c4 + t * c5)
    (hr3 : r3 = a3 * G06 + b3 * G26 + c3 * G66) (hr4 : r4 = a4 * G06 + b4 * G26 + c4 * G66)
    (hr5 : r5 = G06 + b5 * G26 + c5 * G66) (hs0 : 0 < s) (hs1 : s < 1) (hst : 1 < s + t)
    (h : r5 < G06) : r3 < r4 ∨ r3 < r5 := by
  by_contra hh
  push Not at hh
  obtain ⟨h1, h2⟩ := hh
  have e : s * (r3 - r4) + (1 - s) * (r3 - r5) = (s + t - 1) * (r5 - G06) := by
    subst ha3 hb3 hc3 hr3 hr4 hr5; ring
  have l1 : 0 ≤ s * (r3 - r4) := mul_nonneg hs0.le (by linarith)
  have l2 : 0 ≤ (1 - s) * (r3 - r5) := mul_nonneg (sub_nonneg.2 hs1.le) (by linarith)
  have l3 : (s + t - 1) * (r5 - G06) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-! ### The views -/

/-- `LexPos3 a b c` gives `0 ≤ a`. -/
theorem a1w_lexPos3_nonneg {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

set_option maxHeartbeats 1600000 in
/-- **View `W6 = (x1 - x6, x0 - x1, x2 - x1)`**, tie-free: closes when `G02 ≤ 0`, `G26 ≤ 0` (so `G06 > 0` off `OB1`) on
the wall `a5 = 1 < a4`; rim `0 1 2 5 3 4` or `0 1 2 3 4` according to the lex sign of facet `235`. -/
theorem a1w_w6 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1WBase x s t) (hO : ¬ H24K.SAT.OB1 x)
    (h02 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (h26 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) : Gen.LexAny F := by
  have hs1 := a1w_s_lt_one F L
  have L' := L.toBase F
  obtain ⟨hb4, hc4, hb5, hc5⟩ := a1t_pos F
  obtain ⟨ha3, hb3, hc3⟩ := a1w_coords L
  have f2 := a1t_f2 F L'
  have f3 := (a1t_f3 F L').2
  have hK := a1t_K' F L'
  have hG06 : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ := by
    by_contra hh
    push Not at hh
    exact hO ⟨h02, hh, h26⟩
  have hG66 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have zp : ∀ v, ⟪x v - x 1, x 6 - x 1⟫ = oblX0 x v * ⟪x 0 - x 1, x 6 - x 1⟫ +
      oblX2 x v * ⟪x 2 - x 1, x 6 - x 1⟫ + oblX6 x v * ⟪x 6 - x 1, x 6 - x 1⟫ :=
    fun v => inner_rep F v (x 6 - x 1)
  have z5 : ⟪x 5 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ + oblX2 x 5 * ⟪x 2 - x 1, x 6 - x 1⟫ +
      oblX6 x 5 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [zp 5, L.h5]; ring
  have a3pos : 0 < oblX0 x 3 := by rw [ha3]; nlinarith [mul_pos L.hs (sub_pos.2 L.h4)]
  have a3gt : 1 < oblX0 x 3 := by rw [ha3]; nlinarith [mul_pos L.hs (sub_pos.2 L.h4)]
  have f7 := a1w_f7 F a3pos
  have b1 := L.b1
  have I1 := a1w_I1 ha3 hb3 hc3 (zp 3) (zp 4) hs1 L.h4 h26 hG66 b1 f7 L.hs
  have hn6 : 0 < ⟪F.N 6, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  have hl := a1t_lex_of F 6 ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] rfl
  have l01 := hl 0 1 (by simpa using hG06)
  have l02 := hl 0 2 (by linarith)
  have f2' : 0 < ⟪F.N 2, x 1 - x 6⟫ := by rw [F.inner_sub]; linarith
  have f3' : 0 < ⟪F.N 3, x 1 - x 6⟫ := by rw [F.inner_sub]; linarith
  rcases a1t_lexPos3_or_neg (a := ⟪F.N 6, x 1 - x 6⟫) (b := ⟪F.N 6, x 0 - x 1⟫) hn6 with h6 | h6
  · -- rim `0 1 2 3 4`
    have hc3p : 0 < oblX6 x 3 := by rw [hc3]; nlinarith [mul_pos L.hs hc4, mul_pos L.ht hc5]
    rcases lt_or_eq_of_le h26 with hX | hX
    · -- `G26 < 0`: clauses `0 < 1`, `0 < 2`, `1 < 2`, `2 < 3 or 4 < 3`
      refine lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim5 a1tU5 a1tDn5
        [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, true)] h6
        [[(0, 1)], [(0, 2)], [(1, 2)], [(2, 3), (4, 3)]] ⟨l01, l02, hl 1 2 (by simpa using hX), ?_⟩ (by decide)
      rcases I1 with h | h
      · exact Or.inl (hl 2 3 h)
      · exact Or.inr (hl 4 3 h)
    · -- `G26 = 0`: `r3, r4 > r0`
      have h30 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 3 - x 1, x 6 - x 1⟫ := by
        rw [zp 3, hX, ha3]; nlinarith [mul_pos (mul_pos L.hs (sub_pos.2 L.h4)) hG06, mul_pos hc3p hG66]
      have h40 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 4 - x 1, x 6 - x 1⟫ := by
        rw [zp 4, hX]; nlinarith [mul_pos (sub_pos.2 L.h4) hG06, mul_pos hc4 hG66]
      exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim5 a1tU5 a1tDn5
        [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, true)] h6
        [[(0, 1)], [(0, 2)], [(3, 0)], [(4, 0)]] ⟨l01, l02, hl 3 0 h30, hl 4 0 h40⟩ (by decide)
  · -- rim `0 1 2 5 3 4`
    have hBr : 0 ≤ oblX0 x 3 * (oblX2 x 5 - 1) - (oblX2 x 3 - 1) := by
      have key := a1w_f6 F L.h5
      have hp : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
        have := a1w_lexPos3_nonneg h6
        rw [F.inner_sub] at this
        linarith
      have hc : 0 < oblX6 x 3 - oblX0 x 3 * oblX6 x 5 := by
        have b4 := L.b4
        rw [L.h5] at b4
        rw [hc3, ha3]
        nlinarith [mul_pos L.hs b4, mul_pos (sub_pos.2 L.hst) hc5]
      have h1 : 0 ≤ (oblX0 x 3 * (oblX2 x 5 - 1) - (oblX2 x 3 - 1)) * (-F.f 6 (x 1)) := by
        rw [← key]; exact mul_nonneg hc.le hp
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos (neg_pos.2 hneg) (neg_pos.2 (F.neg 6 1 (by decide)))]
    have hcpos : 0 < oblX6 x 3 - oblX0 x 3 * oblX6 x 5 := by
      have b4 := L.b4
      rw [L.h5] at b4
      rw [hc3, ha3]
      nlinarith [mul_pos L.hs b4, mul_pos (sub_pos.2 L.hst) hc5]
    by_cases hA : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ ⟪x 5 - x 1, x 6 - x 1⟫
    · have I2 := a1w_I2 (zp 3) z5 a3gt hBr hcpos h26 hG66 hA
      have h34 : ⟪x 3 - x 1, x 6 - x 1⟫ < ⟪x 4 - x 1, x 6 - x 1⟫ := by
        rcases I1 with h | h
        · exact absurd (lt_of_le_of_lt hA I2) (not_lt.2 h.le)
        · exact h
      rcases lt_or_eq_of_le h26 with hX | hX
      · exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim6 a1tU6 a1tDn6
          [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, false)] h6
          [[(0, 1)], [(0, 2)], [(1, 2)], [(3, 5)], [(4, 3)]]
          ⟨l01, l02, hl 1 2 (by simpa using hX), hl 3 5 I2, hl 4 3 h34⟩ (by decide)
      · have h50 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 5 - x 1, x 6 - x 1⟫ := by
          rw [z5, hX]; nlinarith [mul_pos hc5 hG66]
        exact lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim6 a1tU6 a1tDn6
          [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, false)] h6
          [[(0, 1)], [(0, 2)], [(5, 0)], [(3, 5)], [(4, 3)]]
          ⟨l01, l02, hl 5 0 h50, hl 3 5 I2, hl 4 3 h34⟩ (by decide)
    · push Not at hA
      have hX : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
        rcases lt_or_eq_of_le h26 with h | h
        · exact h
        · exfalso
          have : 0 < ⟪x 5 - x 1, x 6 - x 1⟫ := by rw [z5, h]; nlinarith [mul_pos hc5 hG66]
          linarith
      have h5r : ⟪x 5 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫ := by linarith
      have h5neg : ⟪x 5 - x 1, x 6 - x 1⟫ < 0 := by linarith
      have I3 := a1w_I3 ha3 hb3 hc3 (zp 3) (zp 4) z5 L.hs hs1 L.hst h5r
      refine lexAny_of_view F ![.pair 1 6, .pair 0 1, .pair 2 1] ![0, 0, 0] a1tRim6 a1tU6 a1tDn6
        [(2, 0, .pos), (3, 0, .pos)] ⟨f2', f3'⟩ [] trivial [(6, false)] h6
        [[(0, 1)], [(0, 2)], [(1, 2)], [(0, 5)], [(1, 5)], [(2, 5)], [(4, 3), (5, 3)], [(2, 3), (4, 3)]]
        ⟨l01, l02, hl 1 2 (by simpa using hX), hl 0 5 h5r, hl 1 5 (by simpa using h5neg),
          hl 2 5 hA, ?_, ?_⟩ (by decide)
      · rcases I3 with h | h
        · exact Or.inl (hl 4 3 h)
        · exact Or.inr (hl 5 3 h)
      · rcases I1 with h | h
        · exact Or.inl (hl 2 3 h)
        · exact Or.inr (hl 4 3 h)

/-- **Wall closer** (`a5 = 1 < a4`): off `OB1`, `W2` or `W6` is a lex cell, no tie. -/
theorem a1w_lexAny {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1WBase x s t) (hO : ¬ H24K.SAT.OB1 x) :
    Gen.LexAny F := by
  by_cases h : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0
  · exact a1w_w6 F L hO h.1 h.2
  · refine a1t_w2 F (L.toBase F) ?_
    by_contra hh
    push Not at hh
    exact h hh

/-- The wall data of the mirror wall `a4 = 1 < a5` (the `pi24` image of `A1WBase`): `B2`, `B3`, `B4`. -/
structure A1WBaseM (x : Fin 7 → ℝ³) (s t : ℝ) : Prop where
  hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)
  hs : 0 < s
  ht : 0 < t
  hst : 1 < s + t
  h4 : oblX0 x 4 = 1
  h5 : 1 < oblX0 x 5
  b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3
  b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4
  b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5

theorem A1WBaseM.toSym {s t : ℝ} (L : A1WBaseM x s t) : A1WBase (x ∘ pi24) t s where
  hdec := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [L.hdec, add_comm]
  hs := L.ht
  ht := L.hs
  hst := by linarith [L.hst]
  h5 := by rw [Sym.oblX0_comp_pi24]; simpa using L.h4
  h4 := by rw [Sym.oblX0_comp_pi24]; simpa using L.h5
  b1 := by
    simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
    have := L.b2
    linarith
  b3 := by
    simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5]
    have := L.b4
    linarith
  b4 := by
    simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_4, Sym.pi24_5]
    have := L.b3
    linarith

/-- **Mirror wall closer** (`a4 = 1 < a5`), via `sym24` and `lexAny_sym`. -/
theorem a1w_lexAny_mirror {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (L : A1WBaseM x s t) (hO : ¬ H24K.SAT.OB1 x) :
    Gen.LexAny F :=
  lexAny_sym F (a1w_lexAny (sym24 F) L.toSym (fun h => hO ((ob1_comp_pi24 x).1 h)))

/-! ### The wall disjuncts of `ResWallZ` -/

/-- Every `a5 = 1` or `a4 = 1` disjunct of `ResWallZ` is closed off `OB1` (the double wall `a4 = a5 = 1` stays outside:
`hnd`): the wall data are `B1`-`B4`, the decomposition, `s, t > 0`, `s + t > 1`. -/
theorem resWallZ_single_lexAny {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hnd : ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1))
    (hs0 : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (h : ResWallZ F s t) : Gen.LexAny F := by
  have hw : oblX0 x 5 = 1 ∨ oblX0 x 4 = 1 := by
    obtain ⟨hU, -, -⟩ := h
    rcases hU with ⟨-, -, hw, -⟩ | ⟨-, -, hw, -⟩ | ⟨-, hw | hw⟩ | ⟨hw, -⟩
    · exact Or.inl hw
    · exact Or.inr hw
    · exact Or.inr hw
    · exact Or.inl hw
    · exact Or.inr hw
  rcases hw with hw | hw
  · have h4' : 1 < oblX0 x 4 := lt_of_le_of_ne h4 (fun e => hnd ⟨e.symm, hw⟩)
    exact a1w_lexAny F ⟨hdec, hs0, ht0, hst, hw, h4', b1, b3, b4⟩ hO
  · have h5' : 1 < oblX0 x 5 := lt_of_le_of_ne h5 (fun e => hnd ⟨hw, e.symm⟩)
    exact a1w_lexAny_mirror F ⟨hdec, hs0, ht0, hst, hw, h5', b2, b3, b4⟩ hO

theorem resWallZ_single_false {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hA : ¬ Gen.LexAny F) (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hnd : ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1))
    (hs0 : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (h : ResWallZ F s t) : False :=
  hA (resWallZ_single_lexAny F hO h4 h5 hnd hs0 ht0 hst hdec b1 b2 b3 b4 h)

/-! ### Satisfiable instances of the pure lemmas (`s = 1/2`, `t = 3/4`, `a4 = 2`, `b4 = 1`, `c4 = 4`, `b5 = 2`, `c5 = 1`) -/

example : (6:ℝ) < -1/2 ∨ (6:ℝ) < 19/2 :=
  a1w_I1 (s := 1/2) (t := 3/4) (a3 := 3/2) (b3 := 2) (c3 := 11/4) (a4 := 2) (b4 := 1) (c4 := 4) (b5 := 2) (c5 := 1)
    (G06 := 1) (G26 := -1/2) (G66 := 2) (r3 := 6) (r4 := 19/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : (2:ℝ) < 6 :=
  a1w_I2 (a3 := 3/2) (b3 := 2) (c3 := 11/4) (b5 := 2) (c5 := 1) (G06 := 1) (G26 := -1/2) (G66 := 2) (r3 := 6) (r5 := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (17/4:ℝ) < 11 ∨ (17/4:ℝ) < 0 :=
  a1w_I3 (s := 1/2) (t := 3/4) (a3 := 3/2) (b3 := 2) (c3 := 11/4) (a4 := 2) (b4 := 1) (c4 := 4) (b5 := 2) (c5 := 1)
    (G06 := 5) (G26 := -3) (G66 := 1) (r3 := 17/4) (r4 := 11) (r5 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.T24.OSpec
