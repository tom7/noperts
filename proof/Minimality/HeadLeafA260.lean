module

public import Minimality.SignPatternLeaf
public import Minimality.HeadK06
public import Minimality.HeadRowsD
public import Minimality.HeadRowsB
public import Minimality.HeadRowsC01635
public import Minimality.RowC01234N

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.HeadLeafA260

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf Minimality.TailFlipFacet Minimality.HeadRowsC Minimality.HeadRowsD
  Minimality.HeadRowsC0234 Minimality.HeadRowsB Minimality.HeadRowsC01635 Minimality.HeadK06
  Minimality.RowC01234N

def l260row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

lemma l260row_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = l260row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l260row, hs 1 0, hs 2 0, hs 2 1]
  ring

/-! ## Polynomials.  p q r = x3, b = x4_1, A = x4_0 + x4_2 - 1, d e f = x5, a2 a6 = det(x4-x0, x5-x0, x2-x0 / x6-x0). -/

def l260W (q r : ℝ) : ℝ := q + r - 1
def l260B2 (A b : ℝ) : ℝ := A + b
def l260K4 (p q r A b : ℝ) : ℝ := A * (q + r - 1) - b * p
def l260g (p q r A b : ℝ) : ℝ := r * (A + b) - l260K4 p q r A b
def l260d0 (p q r : ℝ) : ℝ := p + (q + r - 1)
def l260R (p q r d e : ℝ) : ℝ := p * e - (d - 1) * (q + r - 1)
def l260Lam (q a2 a6 : ℝ) : ℝ := q * a2 + (1 - q) * a6
def l260Lam2 (r a2 a6 : ℝ) : ℝ := (1 - r) * a2 + r * a6
def l260D (p q r b A a2 a6 : ℝ) : ℝ :=
  (A + b) * l260Lam q a2 a6 - b * l260d0 p q r * (a2 - a6)
def l260Lq (q r a2 a6 : ℝ) : ℝ := a2 - (q + r - 1) * (a2 - a6)
def l260EA (p q r b A a2 a6 : ℝ) : ℝ :=
  (q + r - 1) * l260D p q r b A a2 a6 + p * (A + b) * l260Lq q r a2 a6

macro "unf260" : tactic => `(tactic| simp only [l260W, l260B2, l260K4, l260g, l260d0, l260R, l260Lam,
  l260Lam2, l260D, l260Lq, l260EA])

lemma l260_D_eq (p q r b A a2 a6 : ℝ) :
    l260D p q r b A a2 a6 = l260B2 A b * l260Lam2 r a2 a6 + l260K4 p q r A b * (a2 - a6) := by
  unf260; ring
lemma l260_Lq_eq (q r a2 a6 : ℝ) :
    l260Lq q r a2 a6 = l260Lam2 r a2 a6 + (1 - q) * (a2 - a6) := by
  unf260; ring

theorem hid260A (p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12 : ℝ) :
  (q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6) * l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b) g00 g11 g22 g01 g02 g12
  + (e * l260EA p q r b A a2 a6 + (f * (q + r - 1) * l260D p q r b A a2 a6 - a2 * l260B2 A b * l260R p q r d e)) * l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12
  + ((q + r - 1) * ((p * l260B2 A b + l260g p q r A b) * l260R p q r d e - p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b))) * l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6)) g00 g11 g22 g01 g02 g12
  + ((q + r - 1) * l260EA p q r b A a2 a6) * l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12
  = 0 * g00 + (-((1 - q) * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 - a2 * l260B2 A b * l260R p q r d e))) * g11
  + (-((q + r - 1) * ((r * f * (q + r - 1) * l260D p q r b A a2 a6 - l260K4 p q r A b * a2 * l260R p q r d e) + p * f * l260g p q r A b * l260Lq q r a2 a6))) * g22 + 0 * g01 + 0 * g02
  + (b * l260d0 p q r * ((q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6)) + f * (1 - q) * ((q + r - 1) * l260EA p q r b A a2 a6) + r * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 - a2 * l260B2 A b * l260R p q r d e)) * g12 := by
  simp only [l260row]
  unf260
  ring

/-! ## Core of V_A (4 rows) -/

theorem coreA260 (p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hq : q < 1) (hW : 0 < q + r - 1) (hr : 0 < r) (hb : 0 < b) (hf : 0 < f)
    (he : 0 < e) (hB2 : 0 < A + b) (hK4 : 0 < l260K4 p q r A b) (hg : 0 < l260g p q r A b)
    (hL : 0 < l260Lam2 r a2 a6) (ha : a6 ≤ a2) (hR : 0 ≤ l260R p q r d e)
    (hL1 : a2 * l260B2 A b * l260R p q r d e < f * l260W q r * l260D p q r b A a2 a6)
    (hL2 : p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b) ≤
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e)
    (r1 : 0 ≤ l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b)
      g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6))
      g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hq' : 0 < 1 - q := by linarith
  have hD : 0 < l260D p q r b A a2 a6 := by
    rw [l260_D_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hB2 hL) (mul_nonneg hK4.le (sub_nonneg.2 ha))
  have hLq : 0 < l260Lq q r a2 a6 := by
    rw [l260_Lq_eq]
    exact add_pos_of_pos_of_nonneg hL (mul_nonneg hq'.le (sub_nonneg.2 ha))
  have hEA : 0 < l260EA p q r b A a2 a6 :=
    add_pos (mul_pos hW hD) (mul_pos (mul_pos hp hB2) hLq)
  have ha2 : 0 < a2 := by
    have : a2 = l260Lq q r a2 a6 + (q + r - 1) * (a2 - a6) := by unf260; ring
    rw [this]; exact add_pos_of_pos_of_nonneg hLq (mul_nonneg hW.le (sub_nonneg.2 ha))
  have hU : 0 < f * (q + r - 1) * l260D p q r b A a2 a6 - a2 * l260B2 A b * l260R p q r d e := by
    have := hL1; unfold l260W at this; linarith
  have hX : 0 < r * f * (q + r - 1) * l260D p q r b A a2 a6 - l260K4 p q r A b * a2 * l260R p q r d e := by
    have h1 : 0 ≤ a2 * l260B2 A b * l260R p q r d e :=
      mul_nonneg (mul_nonneg ha2.le hB2.le) hR
    have h2 : l260K4 p q r A b * (a2 * l260B2 A b * l260R p q r d e) <
        l260K4 p q r A b * (f * (q + r - 1) * l260D p q r b A a2 a6) :=
      mul_lt_mul_of_pos_left (by unfold l260W at hL1; linarith) hK4
    have h3 : l260B2 A b * (r * f * (q + r - 1) * l260D p q r b A a2 a6 -
        l260K4 p q r A b * a2 * l260R p q r d e) >
        f * (q + r - 1) * l260D p q r b A a2 a6 * l260g p q r A b := by
      have : l260B2 A b * (r * f * (q + r - 1) * l260D p q r b A a2 a6 -
        l260K4 p q r A b * a2 * l260R p q r d e) =
        f * (q + r - 1) * l260D p q r b A a2 a6 * l260g p q r A b +
          (l260K4 p q r A b * (f * (q + r - 1) * l260D p q r b A a2 a6) -
            l260K4 p q r A b * (a2 * l260B2 A b * l260R p q r d e)) := by
        unf260; ring
      rw [this]; linarith
    have h4 : 0 < f * (q + r - 1) * l260D p q r b A a2 a6 * l260g p q r A b :=
      mul_pos (mul_pos (mul_pos hf hW) hD) hg
    have h5 : 0 < l260B2 A b * (r * f * (q + r - 1) * l260D p q r b A a2 a6 -
        l260K4 p q r A b * a2 * l260R p q r d e) := by linarith
    exact (pos_iff_pos_of_mul_pos h5).1 hB2
  have hl1 : 0 ≤ (q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6) :=
    mul_nonneg hW.le (add_nonneg (mul_nonneg ha2.le hR) (mul_pos (mul_pos hp hf) hLq).le)
  have hl2 : 0 ≤ e * l260EA p q r b A a2 a6 + (f * (q + r - 1) * l260D p q r b A a2 a6 -
      a2 * l260B2 A b * l260R p q r d e) := add_nonneg (mul_pos he hEA).le hU.le
  have hl3 : 0 ≤ (q + r - 1) * ((p * l260B2 A b + l260g p q r A b) * l260R p q r d e -
      p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b)) :=
    mul_nonneg hW.le (sub_nonneg.2 hL2)
  have hl4 : 0 ≤ (q + r - 1) * l260EA p q r b A a2 a6 := (mul_pos hW hEA).le
  have hN11 : 0 < (1 - q) * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 -
      a2 * l260B2 A b * l260R p q r d e) := mul_pos (mul_pos hq' hW) hU
  have hN22 : 0 ≤ (q + r - 1) * ((r * f * (q + r - 1) * l260D p q r b A a2 a6 -
      l260K4 p q r A b * a2 * l260R p q r d e) + p * f * l260g p q r A b * l260Lq q r a2 a6) :=
    mul_nonneg hW.le (add_pos hX (mul_pos (mul_pos (mul_pos hp hf) hg) hLq)).le
  have hN12 : 0 ≤ b * l260d0 p q r * ((q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6))
      + f * (1 - q) * ((q + r - 1) * l260EA p q r b A a2 a6)
      + r * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 -
        a2 * l260B2 A b * l260R p q r d e) := by
    have hd0 : 0 < l260d0 p q r := by unfold l260d0; linarith
    have := mul_nonneg (mul_pos hb hd0).le hl1
    have := mul_nonneg (mul_pos hf hq').le hl4
    have := mul_nonneg (mul_pos hr hW).le hU.le
    linarith
  refine sign_pattern_leaf
    ![l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b)
        g00 g11 g22 g01 g02 g12,
      l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12,
      l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6)) g00 g11 g22 g01 g02 g12,
      l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12]
    ![(q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6),
      e * l260EA p q r b A a2 a6 + (f * (q + r - 1) * l260D p q r b A a2 a6 -
        a2 * l260B2 A b * l260R p q r d e),
      (q + r - 1) * ((p * l260B2 A b + l260g p q r A b) * l260R p q r d e -
        p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b)),
      (q + r - 1) * l260EA p q r b A a2 a6] ?_ ?_
    0 (-((1 - q) * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 -
      a2 * l260B2 A b * l260R p q r d e)))
    (-((q + r - 1) * ((r * f * (q + r - 1) * l260D p q r b A a2 a6 -
      l260K4 p q r A b * a2 * l260R p q r d e) + p * f * l260g p q r A b * l260Lq q r a2 a6)))
    0 0
    (b * l260d0 p q r * ((q + r - 1) * (a2 * l260R p q r d e + p * f * l260Lq q r a2 a6))
      + f * (1 - q) * ((q + r - 1) * l260EA p q r b A a2 a6)
      + r * (q + r - 1) * (f * (q + r - 1) * l260D p q r b A a2 a6 -
        a2 * l260B2 A b * l260R p q r d e))
    g00 g11 g22 g01 g02 g12 ?_ le_rfl (by linarith) (by linarith) le_rfl le_rfl hN12 ?_
    p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simp [r1, r2, r3, r4]
  · intro j; fin_cases j <;> simp [hl1, hl2, hl3, hl4]
  · have := hid260A p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12
    simp [Fin.sum_univ_four]
    linarith [this]
  · linarith

/-! ## Core of V_A0 (3 rows: K06, C0234C, C01635A) -/

theorem coreA0260 (p q r b d e f A g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hq : q < 1) (hW : 0 < q + r - 1) (hr : 0 < r) (hb : 0 < b) (hf : 0 < f)
    (he : 0 < e) (hB2 : 0 < A + b) (hg : 0 < l260g p q r A b)
    (hL : (p * l260B2 A b + l260g p q r A b) * l260R p q r d e ≤
      p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b))
    (r1 : 0 ≤ l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b)
      g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hq' : 0 < 1 - q := by linarith
  have hd0 : 0 < l260d0 p q r := by unfold l260d0; linarith
  have hS : 0 < p * l260B2 A b + l260g p q r A b :=
    add_pos (mul_pos hp hB2) hg
  have hV : 0 < p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e := by
    have : p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e =
      p * f * l260g p q r A b + (p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b) -
        (p * l260B2 A b + l260g p q r A b) * l260R p q r d e) := by unf260; ring
    rw [this]
    have := mul_pos (mul_pos hp hf) hg
    linarith
  have hl1 : 0 ≤ p ^ 2 * f * (q + r - 1) := by positivity
  have hl2 : 0 ≤ p * e * (p * l260B2 A b + l260g p q r A b) +
      (p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e) :=
    add_nonneg (mul_pos (mul_pos hp he) hS).le hV.le
  have hl4 : 0 ≤ p * (q + r - 1) * (p * l260B2 A b + l260g p q r A b) :=
    (mul_pos (mul_pos hp hW) hS).le
  have hN12 : 0 ≤ b * l260d0 p q r * (p ^ 2 * f * (q + r - 1)) +
      f * (1 - q) * (p * (q + r - 1) * (p * l260B2 A b + l260g p q r A b)) +
      r * (q + r - 1) * (p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e) := by
    have := mul_nonneg (mul_pos hb hd0).le hl1
    have := mul_nonneg (mul_pos hf hq').le hl4
    have := mul_nonneg (mul_pos hr hW).le hV.le
    linarith
  have hN01 : 0 ≤ p * (q + r - 1) * (p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b) -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e) :=
    mul_nonneg (mul_pos hp hW).le (sub_nonneg.2 hL)
  refine sign_pattern_leaf3
    (l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b)
        g00 g11 g22 g01 g02 g12)
    (l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12)
    (l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12)
    (p ^ 2 * f * (q + r - 1))
    (p * e * (p * l260B2 A b + l260g p q r A b) +
      (p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e))
    (p * (q + r - 1) * (p * l260B2 A b + l260g p q r A b))
    r1 r2 r4 hl1 hl2 hl4
    0 (-((1 - q) * (q + r - 1) * (p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e)))
    (-(p * f * (q + r - 1) * (p + r) * l260g p q r A b))
    (p * (q + r - 1) * (p * f * (l260K4 p q r A b - (1 - q) * l260B2 A b) -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e))
    0
    (b * l260d0 p q r * (p ^ 2 * f * (q + r - 1)) +
      f * (1 - q) * (p * (q + r - 1) * (p * l260B2 A b + l260g p q r A b)) +
      r * (q + r - 1) * (p * f * (q + r - 1) * l260B2 A b -
      (p * l260B2 A b + l260g p q r A b) * l260R p q r d e))
    g00 g11 g22 g01 g02 g12 ?_ le_rfl ?_ ?_ hN01 le_rfl hN12 ?_ p00 p11 p22 o01 o02 o12
  · simp only [l260row]
    unf260
    ring
  · linarith [mul_pos hq' (mul_pos hW hV)]
  · have := mul_pos (mul_pos (mul_pos (mul_pos hp hf) hW) (add_pos hp hr)) hg
    linarith
  · have := mul_pos hq' (mul_pos hW hV)
    have := mul_pos (mul_pos (mul_pos (mul_pos hp hf) hW) (add_pos hp hr)) hg
    linarith

/-! ## Y layer -/

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem rowsA0_260 (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234C
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y) (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ l260row (-1) 0 1 (Y 3 0 * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1))
        (Y 4 1 * l260d0 (Y 3 0) (Y 3 1) (Y 3 2))
        (l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1))
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l260row (Y 3 0) (Y 3 1 - 1) (Y 3 2) (Y 3 0) (Y 3 1 + Y 3 2 - 1) 0
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l260row (Y 5 0 - 1) (Y 5 1) (Y 5 2) (-Y 3 0) (1 - Y 3 1) (-Y 3 2)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) := by
  have hs := gram_symm239 E
  have ra := k06_of_not_rupert H hDel hg E hE hnot
  have rb := c0234c_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rc := c01635a_of_not_rupert H hq hd hconv E hE hnot
  rw [l260row_eq _ hs] at ra rb rc
  refine ⟨?_, ?_, ?_⟩
  · simp [l260row, l260B2, l260d0, l260K4, H.hY0, H.hY6] at ra ⊢
    linarith [ra]
  · simp [l260row, H.hY2] at rb ⊢
    linarith [rb]
  · simp [l260row, H.hY0, H.hY2] at rc ⊢
    linarith [rc]

theorem rowN260 (H : Facts Y s t) (hq : Y 3 1 < 1)
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y) (ha : dA6 Y ≤ dA2 Y)
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ l260row 1 0 0 (Y 3 0 * (dA2 Y - dA6 Y)) (l260Lam (Y 3 1) (dA2 Y) (dA6 Y))
        (-(l260Lam2 (Y 3 2) (dA2 Y) (dA6 Y)))
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) := by
  have hs := gram_symm239 E
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have eL : Lam244 Y = l260Lam (Y 3 1) (dA2 Y) (dA6 Y) := by
    unfold Lam244 l260Lam aD dD dA2 dA6
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e30, e31, e32]; ring
  have eL2 : Lam2_244 Y = l260Lam2 (Y 3 2) (dA2 Y) (dA6 Y) := by
    unfold Lam2_244 l260Lam2 aD dD dA2 dA6
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e30, e31, e32]; ring
  have hL1 : 0 < Lam244 Y := by
    rw [eL]; unfold l260Lam
    have := H.p31
    have h2 : 0 < dA2 Y := H.a2
    have h6 : 0 < dA6 Y := H.a6
    nlinarith [mul_pos this h2, mul_pos (sub_pos.2 hq) h6]
  have hL2 : 0 < Lam2_244 Y := by rw [eL2]; exact hLam
  have rn := c01234n_A_of_not_rupert H hL1 hL2 ha hN E hE hnot
  rw [l260row_eq _ hs, rho_x H, rho_y H, rho_z H, eL, eL2] at rn
  have e2 : aD Y 2 = dA2 Y := rfl
  have e6 : aD Y 6 = dA6 Y := rfl
  simp [l260row, H.hY0, H.hY1, e2, e6] at rn ⊢
  linarith [rn]

/-- Vertex V_A0 (3 rows K06, C0234C, C01635A; one literal). -/
theorem head_ob1_rupert_A260_VA0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234C
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y) (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    -- literal L_VA0
    (hL : (Y 3 0 * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) +
        l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1)) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) ≤
      Y 3 0 * Y 5 2 * (l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) -
        (1 - Y 3 1) * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rd⟩ := rowsA0_260 H hDel hg hW hr hAW hLam h31 h35 h45 hq hd hconv E hE hnot
  have hgg : 0 < l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    have e : l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) =
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      unfold l260g l260K4
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [e]; exact hg
  have hB2 : 0 < l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    have h := H.b2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at h
    unfold l260B2; nlinarith [h]
  exact coreA0260 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (Y 4 0 + Y 4 2 - 1)
    _ _ _ _ _ _ H.p30 hq hW (by linarith) H.p41 H.p52 H.p51 hB2 hgg hL ra rb rd
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-- Vertex V_A (4 rows K06, C0234C, C01234N_A, C01635A; literals L_VA1, L_VA2, R >= 0). -/
theorem head_ob1_rupert_A260_VA {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234C
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01234N_A
    (ha : dA6 Y ≤ dA2 Y)
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y) (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    -- literals
    (hR : 0 ≤ l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1))
    (hL1 : dA2 Y * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) <
      Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y))
    (hL2 : Y 3 0 * Y 5 2 * (l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) -
        (1 - Y 3 1) * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1)) ≤
      (Y 3 0 * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) +
        l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1)) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rd⟩ := rowsA0_260 H hDel hg hW hr hAW hLam h31 h35 h45 hq hd hconv E hE hnot
  have rc := rowN260 H hq hLam ha hN E hE hnot
  have hgg : 0 < l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    have e : l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) =
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
      unfold l260g l260K4
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
    rw [e]; exact hg
  have hB2 : 0 < l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    have h := H.b2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at h
    unfold l260B2; nlinarith [h]
  have hK4 : 0 < l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    unfold l260K4; linarith
  exact coreA260 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (Y 4 0 + Y 4 2 - 1)
    (dA2 Y) (dA6 Y) _ _ _ _ _ _ H.p30 hq hW (by linarith) H.p41 H.p52 H.p51 hB2 hK4 hgg hLam ha hR
    hL1 hL2 ra rb rc rd
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

end Ylayer

noncomputable def l260YA : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1486110631/100000000000, 139803572829/200000000000, 17623727901/7812500000], ![20141/31250, 97511/1000000, 5389/6250], ![5369/20000, 142059/100000, 43569/31250], ![0, 0, 1]]

lemma l260_facts_YA : Facts l260YA (409581/200000) (351491/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l260YA] <;> norm_num)
  | (simp [l260YA, Matrix.det_fin_three]; try norm_num)

/-- Facts, all rows' hypotheses, and literals L_VA1, L_VA2, R >= 0 of V_A hold at one shape (fresh pool U275002_000405). -/
theorem l260_instance_A :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
        ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
          (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2 ∧
       0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
       Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
       0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
       0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
       0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
       Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) ∧
      (Y 3 1 < 1 ∧ dH5 Y ≤ dH0 Y ∧ Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1) ∧
      (dA6 Y ≤ dA2 Y ∧ 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) ∧
      (0 ≤ l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) ∧
       dA2 Y * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) <
        Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y) ∧
       Y 3 0 * Y 5 2 * (l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) -
        (1 - Y 3 1) * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1)) ≤
        (Y 3 0 * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) +
        l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1)) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1)) := by
  refine ⟨l260YA, _, _, l260_facts_YA, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals (simp [l260YA, l260W, l260B2, l260K4, l260g, l260d0, l260R, l260Lam, l260Lam2, l260D,
    dA2, dA6, dH0, dH4, dH5, Matrix.det_fin_three])
  all_goals norm_num

noncomputable def l260YA0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![15872610531/31250000000, 30959289571/50000000000, 153178686947/62500000000], ![196143/250000, 18017/1000000, 8681/10000], ![54489/62500, 977/1000, 40587/31250], ![0, 0, 1]]

lemma l260_facts_YA0 : Facts l260YA0 (96413/50000) (598203/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l260YA0] <;> norm_num)
  | (simp [l260YA0, Matrix.det_fin_three]; try norm_num)

/-- Facts, the three rows' hypotheses and literal L_VA0 of V_A0 hold at one shape (fresh pool U275002_000196). -/
theorem l260_instance_A0 :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
        ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
          (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2 ∧
       0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
       Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
       0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
       0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
       0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
       Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) ∧
      (Y 3 1 < 1 ∧ dH5 Y ≤ dH0 Y ∧ Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1) ∧
      ((Y 3 0 * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) +
        l260g (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1)) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) ≤
        Y 3 0 * Y 5 2 * (l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) -
        (1 - Y 3 1) * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1))) := by
  refine ⟨l260YA0, _, _, l260_facts_YA0, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals (simp [l260YA0, l260W, l260B2, l260K4, l260g, l260d0, l260R, l260Lam, l260Lam2, l260D,
    dA2, dA6, dH0, dH4, dH5, Matrix.det_fin_three])
  all_goals norm_num

end Minimality.HeadLeafA260
