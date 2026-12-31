module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bivariate Bernstein sign test on the closed unit square (Task 38)

Formalizes the exact power-to-Bernstein change of basis and positivity tests
used by `7f/review-grid/box.py`:

- `bern d i x = C(d, i) * x^i * (1 - x)^(d - i)`
- `bern_nonneg` and `bern_sum_eq_one`
- `pow_eq_sum_bern`: for `p ≤ d`,
  `x^p = ∑ i ∈ range (d + 1), (C(i, p) / C(d, p)) * bern d i x`
- `bernCoeffs1` / `eval1_eq_sum_bern` and `bern1_pos_of_coeffs_pos`
- `bernCoeffs2` / `eval2_eq_sum_bern2` and `poly2_pos_of_bernCoeffs2_pos`
- `poly2_pos_of_const_dominates`: the cheap constant-term enclosure on `[0, 1]²`.
-/

namespace MinimalityExtra.Bernstein2

open Finset BigOperators

/-- 1D Bernstein basis polynomial of degree `d` and index `i`. -/
def bern (d i : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose d i : ℝ) * x ^ i * (1 - x) ^ (d - i)

lemma bern_nonneg {d i : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bern d i x := by
  unfold bern
  have h1x : 0 ≤ 1 - x := by linarith
  positivity

lemma bern_sum_eq_one (d : ℕ) (x : ℝ) :
    ∑ i ∈ range (d + 1), bern d i x = 1 := by
  have h := add_pow x (1 - x) d
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  unfold bern
  ring

lemma choose_ratio_mul (d i p : ℕ) (hp : p ≤ d) :
    (Nat.choose i p : ℝ) / (Nat.choose d p : ℝ) * (Nat.choose d i : ℝ) =
      if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0 := by
  by_cases hpi : p ≤ i
  · rw [ite_eq_left hpi]
    have hpos : (Nat.choose d p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne'
    have hnat : Nat.choose d i * Nat.choose i p = Nat.choose d p * Nat.choose (d - p) (i - p) :=
      Nat.choose_mul (n := d) (k := i) (s := p) hpi
    field_simp [hpos]
    exact_mod_cast (by linarith [hnat] : Nat.choose i p * Nat.choose d i = Nat.choose d p * Nat.choose (d - p) (i - p))
  · rw [ite_eq_right hpi]
    have hz : Nat.choose i p = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hpi)
    simp [hz]

/-- Exact power-to-Bernstein identity on `ℝ`. -/
theorem pow_eq_sum_bern (d p : ℕ) (hp : p ≤ d) (x : ℝ) :
    x ^ p = ∑ i ∈ range (d + 1),
      ((Nat.choose i p : ℝ) / (Nat.choose d p : ℝ)) * bern d i x := by
  have h1 : x ^ p = x ^ p * (x + (1 - x)) ^ (d - p) := by
    rw [add_sub_cancel, one_pow, mul_one]
  rw [h1, add_pow, mul_sum]
  have hshift :
      ∑ i ∈ range (d + 1), ((Nat.choose i p : ℝ) / (Nat.choose d p : ℝ)) * bern d i x =
      ∑ i ∈ Ico p (d + 1), (Nat.choose (d - p) (i - p) : ℝ) * x ^ i * (1 - x) ^ (d - i) := by
    calc ∑ i ∈ range (d + 1), ((Nat.choose i p : ℝ) / (Nat.choose d p : ℝ)) * bern d i x
        = ∑ i ∈ range (d + 1),
            (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) * x ^ i * (1 - x) ^ (d - i) := by
          refine sum_congr rfl fun i _ => ?_
          unfold bern
          have h := choose_ratio_mul d i p hp
          calc ((Nat.choose i p : ℝ) / (Nat.choose d p : ℝ)) *
                ((Nat.choose d i : ℝ) * x ^ i * (1 - x) ^ (d - i))
              = ((Nat.choose i p : ℝ) / (Nat.choose d p : ℝ) * (Nat.choose d i : ℝ)) *
                x ^ i * (1 - x) ^ (d - i) := by ring
            _ = (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) *
                x ^ i * (1 - x) ^ (d - i) := by rw [h]
      _ = ∑ i ∈ Ico p (d + 1), (Nat.choose (d - p) (i - p) : ℝ) * x ^ i * (1 - x) ^ (d - i) := by
          calc ∑ i ∈ range (d + 1),
                (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) * x ^ i * (1 - x) ^ (d - i)
              = ∑ i ∈ Ico p (d + 1),
                (if p ≤ i then (Nat.choose (d - p) (i - p) : ℝ) else 0) * x ^ i * (1 - x) ^ (d - i) := by
                symm
                refine sum_subset (fun i hi => by
                  simp only [mem_Ico] at hi; exact mem_range.mpr hi.2) fun i hi hni => ?_
                simp only [mem_Ico, mem_range, not_and_or, not_le] at hi hni
                have hlt : i < p := hni.resolve_right (not_not.mpr hi)
                simp [not_le.mpr hlt]
            _ = ∑ i ∈ Ico p (d + 1),
                (Nat.choose (d - p) (i - p) : ℝ) * x ^ i * (1 - x) ^ (d - i) := by
                refine sum_congr rfl fun i hi => by
                  simp only [mem_Ico] at hi
                  simp [hi.1]
  rw [hshift]
  refine sum_nbij' (fun j => j + p) (fun i => i - p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_Ico]
    omega
  · intro i hi
    simp only [mem_Ico] at hi
    simp only [mem_range]
    omega
  · intro j _; omega
  · intro i hi; simp only [mem_Ico] at hi; omega
  · intro j _
    have hpow : x ^ p * x ^ j = x ^ (j + p) := by rw [← pow_add, add_comm]
    have hsub : d - p - j = d - (j + p) := by omega
    have hjp : j + p - p = j := by omega
    rw [hsub, hjp]
    calc x ^ p * (x ^ j * (1 - x) ^ (d - (j + p)) * (Nat.choose (d - p) j : ℝ))
        = (Nat.choose (d - p) j : ℝ) * (x ^ p * x ^ j) * (1 - x) ^ (d - (j + p)) := by ring
      _ = (Nat.choose (d - p) j : ℝ) * x ^ (j + p) * (1 - x) ^ (d - (j + p)) := by rw [hpow]

/-- Evaluate a 1D power-basis polynomial with coefficients `c`. -/
def eval1 {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ p : Fin (d + 1), c p * x ^ p.val

/-- Power-to-Bernstein conversion in 1D (matches `change` in `box.py`). -/
noncomputable def bernCoeffs1 {d : ℕ} (c : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  ∑ p : Fin (d + 1), ((Nat.choose i.val p.val : ℝ) / (Nat.choose d p.val : ℝ)) * c p

theorem eval1_eq_sum_bern {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) :
    eval1 c x = ∑ i : Fin (d + 1), bernCoeffs1 c i * bern d i.val x := by
  unfold eval1 bernCoeffs1
  calc ∑ p : Fin (d + 1), c p * x ^ p.val
      = ∑ p : Fin (d + 1), c p *
          ∑ i : Fin (d + 1), ((Nat.choose i.val p.val : ℝ) / (Nat.choose d p.val : ℝ)) * bern d i.val x := by
        refine sum_congr rfl fun p _ => ?_
        congr 1
        rw [pow_eq_sum_bern d p.val (Nat.le_of_lt_succ p.isLt) x]
        rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ p : Fin (d + 1), ∑ i : Fin (d + 1),
          ((Nat.choose i.val p.val : ℝ) / (Nat.choose d p.val : ℝ)) * c p * bern d i.val x := by
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin (d + 1), ∑ p : Fin (d + 1),
          ((Nat.choose i.val p.val : ℝ) / (Nat.choose d p.val : ℝ)) * c p * bern d i.val x := sum_comm
    _ = ∑ i : Fin (d + 1),
          (∑ p : Fin (d + 1), ((Nat.choose i.val p.val : ℝ) / (Nat.choose d p.val : ℝ)) * c p) *
            bern d i.val x := by
        refine sum_congr rfl fun i _ => by rw [sum_mul]

theorem bern1_pos_of_coeffs_pos {d : ℕ} {b : Fin (d + 1) → ℝ}
    (hb : ∀ i, 0 < b i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < ∑ i : Fin (d + 1), b i * bern d i.val x := by
  have hsum1 : ∑ i : Fin (d + 1), bern d i.val x = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => bern d i x)]
    exact bern_sum_eq_one d x
  have hpos_exists : ∃ i : Fin (d + 1), 0 < bern d i.val x := by
    by_contra h
    push Not at h
    have hzero : ∀ i : Fin (d + 1), bern d i.val x = 0 := fun i =>
      le_antisymm (h i) (bern_nonneg hx0 hx1)
    have : ∑ i : Fin (d + 1), bern d i.val x = 0 :=
      sum_eq_zero fun i _ => hzero i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_exists
  exact sum_pos' (fun i _ => mul_nonneg (hb i).le (bern_nonneg hx0 hx1))
    ⟨i₀, mem_univ i₀, mul_pos (hb i₀) hi₀⟩

/-- Evaluate a bivariate power-basis polynomial on `ℝ × ℝ`. -/
def eval2 {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), c i j * x ^ i.val * y ^ j.val

/-- Bivariate power-to-Bernstein coefficients, converted one axis at a time. -/
noncomputable def bernCoeffs2 {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℝ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℝ :=
  bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i

theorem eval2_eq_sum_bern2 {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℝ) (x y : ℝ) :
    eval2 c x y =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        bernCoeffs2 c i j * bern m i.val x * bern n j.val y := by
  unfold eval2 bernCoeffs2
  calc ∑ p : Fin (m + 1), ∑ q : Fin (n + 1), c p q * x ^ p.val * y ^ q.val
      = ∑ p : Fin (m + 1), eval1 (c p) y * x ^ p.val := by
        refine sum_congr rfl fun p _ => ?_
        unfold eval1
        rw [sum_mul]
        refine sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin (m + 1),
          (∑ j : Fin (n + 1), bernCoeffs1 (c p) j * bern n j.val y) * x ^ p.val := by
        refine sum_congr rfl fun p _ => by rw [eval1_eq_sum_bern]
    _ = ∑ j : Fin (n + 1),
          (∑ p : Fin (m + 1), bernCoeffs1 (c p) j * x ^ p.val) * bern n j.val y := by
        calc ∑ p : Fin (m + 1),
              (∑ j : Fin (n + 1), bernCoeffs1 (c p) j * bern n j.val y) * x ^ p.val
            = ∑ p : Fin (m + 1), ∑ j : Fin (n + 1),
                bernCoeffs1 (c p) j * x ^ p.val * bern n j.val y := by
              refine sum_congr rfl fun p _ => by
                rw [sum_mul]
                refine sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin (n + 1), ∑ p : Fin (m + 1),
                bernCoeffs1 (c p) j * x ^ p.val * bern n j.val y := sum_comm
          _ = ∑ j : Fin (n + 1),
                (∑ p : Fin (m + 1), bernCoeffs1 (c p) j * x ^ p.val) * bern n j.val y := by
              refine sum_congr rfl fun j _ => by rw [sum_mul]
    _ = ∑ j : Fin (n + 1),
          (∑ i : Fin (m + 1), bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i * bern m i.val x) *
            bern n j.val y := by
        refine sum_congr rfl fun j _ => by
          congr 1
          exact eval1_eq_sum_bern (fun p => bernCoeffs1 (c p) j) x
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
          bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i * bern m i.val x * bern n j.val y := by
        calc ∑ j : Fin (n + 1),
              (∑ i : Fin (m + 1), bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i * bern m i.val x) *
                bern n j.val y
            = ∑ j : Fin (n + 1), ∑ i : Fin (m + 1),
                bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i * bern m i.val x * bern n j.val y := by
              refine sum_congr rfl fun j _ => by rw [sum_mul]
          _ = ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
                bernCoeffs1 (fun p => bernCoeffs1 (c p) j) i * bern m i.val x * bern n j.val y :=
              sum_comm

/-- Bivariate Bernstein sign test: strictly positive Bernstein coefficients imply
    strict positivity on the entire closed unit square `[0, 1]²`. -/
theorem poly2_pos_of_bernCoeffs2_pos {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hb : ∀ i j, 0 < bernCoeffs2 c i j)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 c x y := by
  rw [eval2_eq_sum_bern2]
  have hinner : ∀ i : Fin (m + 1),
      0 < ∑ j : Fin (n + 1), bernCoeffs2 c i j * bern n j.val y := fun i =>
    bern1_pos_of_coeffs_pos (hb i) hy0 hy1
  have hrewrite :
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        bernCoeffs2 c i j * bern m i.val x * bern n j.val y =
      ∑ i : Fin (m + 1),
        (∑ j : Fin (n + 1), bernCoeffs2 c i j * bern n j.val y) * bern m i.val x := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hrewrite]
  exact bern1_pos_of_coeffs_pos hinner hx0 hx1

/-- Negative-sign corollary of `poly2_pos_of_bernCoeffs2_pos`. -/
theorem poly2_neg_of_bernCoeffs2_neg {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hb : ∀ i j, bernCoeffs2 c i j < 0)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    eval2 c x y < 0 := by
  have hneg : ∀ i j, 0 < bernCoeffs2 (fun p q => -c p q) i j := by
    intro i j
    have : bernCoeffs2 (fun p q => -c p q) i j = -bernCoeffs2 c i j := by
      unfold bernCoeffs2 bernCoeffs1
      simp only [mul_neg, sum_neg_distrib]
    linarith [hb i j]
  have hpos := poly2_pos_of_bernCoeffs2_pos hneg hx0 hx1 hy0 hy1
  have heq : eval2 (fun p q => -c p q) x y = -eval2 c x y := by
    unfold eval2
    simp only [neg_mul, sum_neg_distrib]
  linarith

/-- Cheap constant-term enclosure on `[0, 1]²`: if the constant term exceeds the
    sum of the absolute values of all other coefficients, the polynomial is strictly positive. -/
theorem poly2_pos_of_const_dominates {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hdom : ∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0), |c p.1 p.2| < c 0 0)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 c x y := by
  have heval : eval2 c x y =
      c 0 0 + ∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0),
        c p.1 p.2 * x ^ p.1.val * y ^ p.2.val := by
    unfold eval2
    rw [← sum_product', univ_product_univ]
    have hsplit := add_sum_erase (univ : Finset (Fin (m + 1) × Fin (n + 1)))
      (fun p => c p.1 p.2 * x ^ p.1.val * y ^ p.2.val) (mem_univ (0, 0))
    simp [pow_zero]
  rw [heval]
  have hbound :
      -(∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0), |c p.1 p.2|) ≤
      ∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0),
        c p.1 p.2 * x ^ p.1.val * y ^ p.2.val := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p _ => ?_
    have hpx0 : 0 ≤ x ^ p.1.val := pow_nonneg hx0 _
    have hpx1 : x ^ p.1.val ≤ 1 := pow_le_one₀ hx0 hx1
    have hpy0 : 0 ≤ y ^ p.2.val := pow_nonneg hy0 _
    have hpy1 : y ^ p.2.val ≤ 1 := pow_le_one₀ hy0 hy1
    have hprod0 : 0 ≤ x ^ p.1.val * y ^ p.2.val := mul_nonneg hpx0 hpy0
    have hprod1 : x ^ p.1.val * y ^ p.2.val ≤ 1 := by nlinarith
    have hneg : -|c p.1 p.2| ≤ c p.1 p.2 := neg_abs_le _
    calc -|c p.1 p.2|
        = -(|c p.1 p.2| * 1) := by ring
      _ ≤ -(|c p.1 p.2| * (x ^ p.1.val * y ^ p.2.val)) := by
          nlinarith [abs_nonneg (c p.1 p.2)]
      _ = (-|c p.1 p.2|) * (x ^ p.1.val * y ^ p.2.val) := by ring
      _ ≤ c p.1 p.2 * (x ^ p.1.val * y ^ p.2.val) :=
          mul_le_mul_of_nonneg_right hneg hprod0
      _ = c p.1 p.2 * x ^ p.1.val * y ^ p.2.val := by ring
  linarith

/-- Computable 1D power-to-Bernstein conversion over `ℚ`. -/
def bernCoeffs1Q {d : ℕ} (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : ℚ :=
  ∑ p : Fin (d + 1), ((Nat.choose i.val p.val : ℚ) / (Nat.choose d p.val : ℚ)) * c p

/-- Computable 2D power-to-Bernstein conversion over `ℚ`. -/
def bernCoeffs2Q {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℚ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℚ :=
  bernCoeffs1Q (fun p => bernCoeffs1Q (c p) j) i

lemma bernCoeffs1Q_cast {d : ℕ} (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    ((bernCoeffs1Q c i : ℚ) : ℝ) = bernCoeffs1 (fun p => (c p : ℝ)) i := by
  unfold bernCoeffs1Q bernCoeffs1
  change (Rat.castHom ℝ) (∑ p, _) = _
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]

lemma bernCoeffs2Q_cast {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1) → ℚ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ((bernCoeffs2Q c i j : ℚ) : ℝ) = bernCoeffs2 (fun p q => (c p q : ℝ)) i j := by
  unfold bernCoeffs2Q bernCoeffs2
  rw [bernCoeffs1Q_cast]
  congr 1
  funext p
  exact bernCoeffs1Q_cast (c p) j

/-- Rational bivariate Bernstein sign test: if all computable rational Bernstein
    coefficients are positive, the real polynomial is strictly positive on `[0, 1]²`. -/
theorem poly2_pos_of_bernCoeffs2Q_pos {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℚ}
    (hb : ∀ i j, 0 < bernCoeffs2Q c i j)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 (fun p q => (c p q : ℝ)) x y :=
  poly2_pos_of_bernCoeffs2_pos
    (fun i j => by rw [← bernCoeffs2Q_cast]; exact_mod_cast hb i j)
    hx0 hx1 hy0 hy1

/-- Integer-scaled bivariate Bernstein sign test using `bernCoeffs2Q`. -/
theorem poly2_pos_of_int_bern_pos {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℤ}
    (hb : ∀ i j, 0 < bernCoeffs2Q (fun p q => (c p q : ℚ)) i j)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 (fun p q => (c p q : ℝ)) x y := by
  have hcast : (fun p q => ((c p q : ℚ) : ℝ)) = (fun p q => (c p q : ℝ)) := by
    funext p q; norm_cast
  rw [← hcast]
  exact poly2_pos_of_bernCoeffs2Q_pos hb hx0 hx1 hy0 hy1

/-- Integer constant-term dominance shortcut on `[0, 1]²`: checks a single
    integer inequality `∑_{(p,q)≠(0,0)} |c p q| < c 0 0`. -/
theorem poly2_pos_of_const_dominates_int {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℤ}
    (hdom : ∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0), |c p.1 p.2| < c 0 0)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 (fun p q => (c p q : ℝ)) x y := by
  refine poly2_pos_of_const_dominates ?_ hx0 hx1 hy0 hy1
  have hcast :
      ∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0), |(c p.1 p.2 : ℝ)| =
      ((∑ p ∈ (univ : Finset (Fin (m + 1) × Fin (n + 1))).erase (0, 0), |c p.1 p.2| : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast hdom

/-- Scaled integer 1D power-to-Bernstein conversion (no division/GCDs).
    Valid whenever `∀ p ≤ d, Nat.choose d p ∣ D` and `0 < D`. -/
def bernCoeffs1Z {d : ℕ} (D : ℕ) (c : Fin (d + 1) → ℤ) (i : Fin (d + 1)) : ℤ :=
  ∑ p : Fin (d + 1), (Nat.choose i.val p.val : ℤ) * ((D / Nat.choose d p.val : ℕ) : ℤ) * c p

/-- Scaled integer 2D power-to-Bernstein conversion, one axis at a time. -/
def bernCoeffs2Z {m n : ℕ} (Dm Dn : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℤ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℤ :=
  bernCoeffs1Z Dm (fun p => bernCoeffs1Z Dn (c p) j) i

lemma bernCoeffs1Z_cast {d : ℕ} {D : ℕ} (hD : ∀ p ≤ d, Nat.choose d p ∣ D)
    (c : Fin (d + 1) → ℤ) (i : Fin (d + 1)) :
    ((bernCoeffs1Z D c i : ℤ) : ℚ) = (D : ℚ) * bernCoeffs1Q (fun p => (c p : ℚ)) i := by
  unfold bernCoeffs1Z bernCoeffs1Q
  rw [mul_sum]
  change (Int.castRingHom ℚ) (∑ p, _) = _
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  have hp : p.val ≤ d := Nat.le_of_lt_succ p.isLt
  have hpos : (Nat.choose d p.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne'
  have hdiv : ((D / Nat.choose d p.val : ℕ) : ℚ) * (Nat.choose d p.val : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hD p.val hp)
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast]
  field_simp [hpos]
  calc (Nat.choose i.val p.val : ℚ) * ((D / Nat.choose d p.val : ℕ) : ℚ) * (c p : ℚ) *
        (Nat.choose d p.val : ℚ)
      = (Nat.choose i.val p.val : ℚ) *
          (((D / Nat.choose d p.val : ℕ) : ℚ) * (Nat.choose d p.val : ℚ)) * (c p : ℚ) := by ring
    _ = (Nat.choose i.val p.val : ℚ) * (D : ℚ) * (c p : ℚ) := by rw [hdiv]
    _ = (Nat.choose i.val p.val : ℚ) * (c p : ℚ) * (D : ℚ) := by ring

lemma bernCoeffs2Z_cast {m n : ℕ} {Dm Dn : ℕ}
    (hDm : ∀ p ≤ m, Nat.choose m p ∣ Dm)
    (hDn : ∀ q ≤ n, Nat.choose n q ∣ Dn)
    (c : Fin (m + 1) → Fin (n + 1) → ℤ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ((bernCoeffs2Z Dm Dn c i j : ℤ) : ℚ) =
      (Dm : ℚ) * (Dn : ℚ) * bernCoeffs2Q (fun p q => (c p q : ℚ)) i j := by
  unfold bernCoeffs2Z bernCoeffs2Q
  rw [bernCoeffs1Z_cast hDm]
  have hinner : (fun p => ((bernCoeffs1Z Dn (c p) j : ℤ) : ℚ)) =
      (fun p => (Dn : ℚ) * bernCoeffs1Q (fun q => (c p q : ℚ)) j) := by
    funext p; exact bernCoeffs1Z_cast hDn (c p) j
  rw [hinner]
  unfold bernCoeffs1Q
  rw [mul_assoc, mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun p _ => by dsimp only; ring

/-- Pure-integer bivariate Bernstein positivity test on `[0, 1]²`. -/
theorem poly2_pos_of_bernCoeffs2Z_pos {m n : ℕ} {Dm Dn : ℕ}
    (hDm_pos : 0 < Dm) (hDn_pos : 0 < Dn)
    (hDm : ∀ p ≤ m, Nat.choose m p ∣ Dm)
    (hDn : ∀ q ≤ n, Nat.choose n q ∣ Dn)
    {c : Fin (m + 1) → Fin (n + 1) → ℤ}
    (hb : ∀ i j, 0 < bernCoeffs2Z Dm Dn c i j)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < eval2 (fun p q => (c p q : ℝ)) x y := by
  refine poly2_pos_of_int_bern_pos ?_ hx0 hx1 hy0 hy1
  intro i j
  have hcast := bernCoeffs2Z_cast hDm hDn c i j
  have hposZ : (0 : ℚ) < ((bernCoeffs2Z Dm Dn c i j : ℤ) : ℚ) := by exact_mod_cast hb i j
  have hscale : (0 : ℚ) < (Dm : ℚ) * (Dn : ℚ) := by positivity
  rw [hcast] at hposZ
  exact pos_of_mul_pos_right hposZ hscale.le

end MinimalityExtra.Bernstein2
