module

public import Minimality.C2K0
public import Minimality.U36

@[expose] public section

/-!
# Leaf e (`C2K0.C2ResK0R`) closed by `U36.e23_lexAny` (Carbon A626 sec. 1)

Pure-real core (`core_raw`), inner-product frame lemma (`frame_core`), and the wiring.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.H24K.SAT
  Minimality.ChainAssembly Minimality.G10Core5 Minimality.MidAssembly Minimality.T24.Sym

namespace Minimality.LeafE

/-- Pure algebra.  `a, b, c` are the Gram entries `G01, G02, G12` of `e0, e2, e6` (`= -i, -j, -k`). -/
theorem core_raw (p q r o g X Y a b c : ℝ) (ho : 0 < o) (hr : 1 < r) (hq : q ≤ 1)
    (hpo : o * p = q + r - 1) (hX : 0 < X) (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0)
    (hPD : 0 < g * Y - b ^ 2) (hS : 0 < g + o * a) (hbox : g - b ≤ o * (Y - b))
    (t1 : g + o * a - a - o * X = 0)
    (t3 : (p - 1) * (g + o * a) + q * (a + o * X) + r * (b + o * c) = 0)
    (horth : (p * g + (q - 1) * a + r * b) + o * (p * a + (q - 1) * X + r * c) = 0) :
    0 < p * b + (q - 1) * c + r * Y ∧
      0 < r * o * (p * b + (q - 1) * c + r * Y) - (o + 1 - r) * (p * g + (q - 1) * a + r * b) := by
  obtain ⟨i, rfl⟩ : ∃ i, a = -i := ⟨-a, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = -j := ⟨-b, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = -k := ⟨-c, by ring⟩
  obtain ⟨u, rfl⟩ : ∃ u, q = 1 - u := ⟨1 - q, by ring⟩
  have hi : 0 ≤ i := by linarith
  have hj : 0 ≤ j := by linarith
  have hk : 0 ≤ k := by linarith
  have hu : 0 ≤ u := by linarith
  have hSp : 0 < o * X - i := by linarith only [hS, t1]
  have hZ0 : p * g + (1 - u - 1) * -i + r * -j = r * i + u * (o * X - i) + o * r * k := by
    linear_combination horth + i * hpo
  have R3 : r * o * j = (r - u * (1 + o)) * (o * X - i) - r * o ^ 2 * k := by
    linear_combination (-o) * t3 + (o * X - i) * hpo + o * (p - 1) * t1
  have hE : o * (p * -j + (1 - u - 1) * -k + r * Y) -
      (u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k) =
      r * (o * (Y + j) - (g + j)) := by
    linear_combination (-1) * R3 + r * t1 - j * hpo
  have hbox' : 0 ≤ o * (Y + j) - (g + j) := by linarith only [hbox]
  have B1 : u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k ≤
      o * (p * -j + (1 - u - 1) * -k + r * Y) := by
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hbox', hr, hE, hbox']
  have hL0 : 0 ≤ u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k := by
    have h1 : 0 ≤ u * (1 + o) * (o * X - i) := by positivity
    have h2 : 0 ≤ r * o * i := by positivity
    have h3 : 0 ≤ u * j := by positivity
    have h4 : 0 ≤ (r * o ^ 2 + o * u) * k := by positivity
    linarith
  have hZ6 : 0 < p * -j + (1 - u - 1) * -k + r * Y := by
    by_cases hL : 0 < u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k
    · have : 0 < o * (p * -j + (1 - u - 1) * -k + r * Y) := by linarith
      exact pos_of_mul_pos_right this ho.le
    · push Not at hL
      have h1 : 0 ≤ u * (1 + o) * (o * X - i) := by positivity
      have h2 : 0 ≤ r * o * i := by positivity
      have h3 : 0 ≤ u * j := by positivity
      have h4 : 0 ≤ (r * o ^ 2 + o * u) * k := by positivity
      have hu0 : u = 0 := by
        by_contra hne
        have : 0 < u := lt_of_le_of_ne hu (Ne.symm hne)
        have : 0 < u * (1 + o) * (o * X - i) := by positivity
        linarith
      subst hu0
      have hi0 : i = 0 := by
        by_contra hne
        have : 0 < i := lt_of_le_of_ne hi (Ne.symm hne)
        have : 0 < r * o * i := by positivity
        linarith
      subst hi0
      have hk0 : k = 0 := by
        by_contra hne
        have : 0 < k := lt_of_le_of_ne hk (Ne.symm hne)
        have : 0 < (r * o ^ 2 + o * 0) * k := by positivity
        linarith
      subst hk0
      have hjX : j = X := by
        have : r * o * (j - X) = 0 := by linear_combination R3
        rcases mul_eq_zero.1 this with h | h
        · exfalso; have : 0 < r * o := by positivity
          linarith
        · linarith
      subst hjX
      have hg : g = o * j := by linarith
      subst hg
      have hOY : j < o * Y := by
        by_contra hn; push Not at hn
        linarith only [mul_nonneg hX.le (sub_nonneg.2 hn), hPD, hX, hn]
      have : o * (p * -j + (1 - 0 - 1) * -0 + r * Y) = r * (o * Y - j) := by
        linear_combination (-j) * hpo
      have : 0 < o * (p * -j + (1 - 0 - 1) * -0 + r * Y) := by
        rw [this]; exact mul_pos (by linarith) (by linarith)
      exact pos_of_mul_pos_right this ho.le
  refine ⟨hZ6, ?_⟩
  have hZ0nn : 0 ≤ p * g + (1 - u - 1) * -i + r * -j := by
    rw [hZ0]; positivity
  have hLo : (r * o ^ 2 + 0) = r * o ^ 2 := by ring
  have hdiff : u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k -
      o * (p * g + (1 - u - 1) * -i + r * -j) = u * ((o * X - i) + j + o * k) := by
    rw [hZ0]; ring
  have hdnn : 0 ≤ u * ((o * X - i) + j + o * k) := by positivity
  have hW : (r - 1) * (o + 1) * (p * g + (1 - u - 1) * -i + r * -j) ≤
      r * o * (p * -j + (1 - u - 1) * -k + r * Y) -
        (o + 1 - r) * (p * g + (1 - u - 1) * -i + r * -j) := by
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (sub_nonneg.2 B1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r) (sub_nonneg.2 (show o * (p * g + (1 - u - 1) * -i + r * -j) ≤
        u * (1 + o) * (o * X - i) + r * o * i + u * j + (r * o ^ 2 + o * u) * k by linarith)),
      hr, B1, hdiff, hdnn]
  rcases hZ0nn.lt_or_eq with h | h
  · have : 0 < (r - 1) * (o + 1) * (p * g + (1 - u - 1) * -i + r * -j) := by
      have : 0 < (r - 1) * (o + 1) := by nlinarith only [hr, ho]
      exact mul_pos this h
    linarith
  · rw [← h]
    have : 0 < r * o * (p * -j + (1 - u - 1) * -k + r * Y) := by
      have : 0 < r * o := by positivity
      exact mul_pos this hZ6
    linarith

/-- The frame version, in an inner product space. -/
theorem frame_core (e0 e2 e6 : ℝ³) (p q r o : ℝ) (ho : 0 < o) (hr : 1 < r) (hq : q ≤ 1)
    (hpo : o * p = q + r - 1) (hX : 0 < ⟪e2, e2⟫) (ha : ⟪e0, e2⟫ ≤ 0) (hb : ⟪e0, e6⟫ ≤ 0)
    (hc : ⟪e2, e6⟫ ≤ 0) (hPD : 0 < ⟪e0, e0⟫ * ⟪e6, e6⟫ - ⟪e0, e6⟫ ^ 2)
    (hbox : ⟪e0, e0⟫ - ⟪e0, e6⟫ ≤ o * (⟪e6, e6⟫ - ⟪e0, e6⟫))
    (hS : 0 < ⟪e0, e0 + o • e2⟫)
    (t1 : ⟪e0 - e2, e0 + o • e2⟫ = 0)
    (t3 : ⟪(p - 1) • e0 + q • e2 + r • e6, e0 + o • e2⟫ = 0)
    (horth : ⟪p • e0 + (q - 1) • e2 + r • e6, e0 + o • e2⟫ = 0) :
    0 < ⟪e6, p • e0 + (q - 1) • e2 + r • e6⟫ ∧
      0 < o * ⟪(p - 1) • e0 + q • e2 + r • e6, p • e0 + (q - 1) • e2 + r • e6⟫ := by
  have c20 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm _ _
  have c60 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm _ _
  have c62 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, c20, c60, c62] at t1 t3 horth hS ⊢
  have := core_raw p q r o ⟪e0, e0⟫ ⟪e2, e2⟫ ⟪e6, e6⟫ ⟪e0, e2⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ ho hr hq hpo hX
    ha hb hc hPD (by linarith only [hS, t1, t3]) hbox (by linarith only [hS, t1, t3]) (by linarith only [hS, t1, t3]) (by linarith only [hS, t1, t3])
  obtain ⟨h1, h2⟩ := this
  refine ⟨by linarith, ?_⟩
  refine lt_of_lt_of_eq h2 ?_
  linear_combination (-(p * ⟪e0, e0⟫ + (q - 1) * ⟪e0, e2⟫ + r * ⟪e0, e6⟫)) * hpo + (-q) * horth

theorem c2ResK0R_closed : C2K0.C2ResK0R := by
  intro x F s t C hk htie h30 hu hN8 hE
  obtain ⟨hCR, -, -, hR, -, -, hq, hr, -, -, -⟩ := id C
  obtain ⟨-, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hO : OB1 x := hCR.1
  have ho := C2E9.omega3_pos_of_r F hr'
  have hpo := C2E36.omega3_mul_X0 F
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hfr := C2K0.f_lt_r F hr' hk
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    have hne : x 2 - x 1 ≠ 0 := by
      intro h
      have n := F.neg 1 2 (by decide)
      rw [show x 2 = x 1 from sub_eq_zero.1 h, F.zero 1 1 (by decide)] at n; exact lt_irrefl _ n
    exact real_inner_self_pos.2 hne
  have hPD := C2K0.cs06 F
  have hbox : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ≤
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
    have h := G10Core1.box_n7 (sym24 F) hR.1.2
    rw [omega3_comp_pi24] at h
    exact h
  have hbe := C2K0.eb x
  have e2b : ⟪x 2 - x 1, C2E9.bE9 x⟫ = ⟪x 0 - x 1, C2E9.bE9 x⟫ := by
    rw [inner_sub_left, inner_sub_left, htie]
  have hS : 0 < ⟪x 0 - x 1, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
    have hb0 : C2E9.bE9 x ≠ 0 := fun h => by
      have := C2E9.n1_b F ho; rw [h] at this; simp at this
    have hbb := real_inner_self_pos.2 hb0
    have e : ⟪C2E9.bE9 x, C2E9.bE9 x⟫ = (1 + omega3 x) * ⟪x 0 - x 1, C2E9.bE9 x⟫ := by
      conv_lhs => rw [hbe]
      rw [inner_add_left, real_inner_smul_left, ← hbe, e2b]; ring
    rw [← hbe]
    have : 0 < (1 + omega3 x) * ⟪x 0 - x 1, C2E9.bE9 x⟫ := by rw [← e]; exact hbb
    exact pos_of_mul_pos_right this (by linarith)
  have t1 : ⟪(x 0 - x 1) - (x 2 - x 1), (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ = 0 := by
    rw [← hbe, sub_sub_sub_cancel_right, inner_sub_left, htie, sub_self]
  have hv3 : (oblX0 x 3 - 1) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) =
      x 3 - x 0 := by
    have := Cell2LC.hrep x F 3
    rw [show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, this]; module
  have hu3 : oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) =
      x 3 - x 2 := by
    have := Cell2LC.hrep x F 3
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, this]; module
  have t3 : ⟪(oblX0 x 3 - 1) • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1),
      (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ = 0 := by
    rw [hv3, ← hbe, inner_sub_left, h30, sub_self]
  have horth : ⟪oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1),
      (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ = 0 := by
    rw [hu3, ← hbe, inner_sub_left, h30, htie, sub_self]
  obtain ⟨h6, hD⟩ := frame_core (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) ho hr' hq' hpo hX hO.1 hO.2.1 hO.2.2 hPD hbox hS t1 t3 horth
  rw [hu3] at h6 hD
  rw [hv3] at hD
  have hDpos : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := pos_of_mul_pos_right hD ho.le
  have hbu : ⟪C2E9.bE9 x, x 3 - x 2⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, h30, htie, sub_self]
  have key := C2K0.key_k0 F hk (x 3 - x 2)
  rw [hbu, mul_zero] at key
  have key' : oblX6 x 3 * ⟪x 5 - x 0, x 3 - x 2⟫ = oblX6 x 5 * ⟪x 3 - x 0, x 3 - x 2⟫ := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  have e50 : ⟪x 5 - x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ - ⟪x 0, x 3 - x 2⟫ := inner_sub_left _ _ _
  have e30 : ⟪x 3 - x 0, x 3 - x 2⟫ = ⟪x 3, x 3 - x 2⟫ - ⟪x 0, x 3 - x 2⟫ := inner_sub_left _ _ _
  have e61 : ⟪x 6 - x 1, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ - ⟪x 1, x 3 - x 2⟫ := inner_sub_left _ _ _
  have hr0 : 0 < oblX6 x 3 := by linarith
  have h05 : ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ := by
    have : 0 < ⟪x 5 - x 0, x 3 - x 2⟫ := by
      have : 0 < oblX6 x 3 * ⟪x 5 - x 0, x 3 - x 2⟫ := by rw [key']; exact mul_pos hf hDpos
      exact pos_of_mul_pos_right this hr0.le
    linarith
  have h53 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have : ⟪x 5 - x 0, x 3 - x 2⟫ < ⟪x 3 - x 0, x 3 - x 2⟫ := by
      by_contra hn; push Not at hn
      linarith only [mul_nonneg hr0.le (sub_nonneg.2 hn), mul_pos (sub_pos.2 hfr) hDpos, key', hr0,
        hn, hfr, hDpos]
    linarith
  have h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by linarith
  exact (hLx (U36.e23_lexAny F hq' h05 h53 h16)).elim

end Minimality.LeafE
