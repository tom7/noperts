module

public import Minimality.SignPatternLeaf
public import Minimality.TailLamPos
public import Minimality.LamZeroRows
public import Minimality.PStarPivot36
public import Minimality.HeadRowsC0234

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailLeafA243

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf

/-! ## Real-variable layer (p q r = x3, a b c = x4, d e f = x5) -/

def a243W (q r : ℝ) : ℝ := q + r - 1
def a243d0 (p q r : ℝ) : ℝ := p + (q + r - 1)
def a243A4 (a c : ℝ) : ℝ := a + c - 1
def a243B2 (a b c : ℝ) : ℝ := a + b + c - 1
def a243K4 (p q r a b c : ℝ) : ℝ := (a + c - 1) * (q + r - 1) - b * p
def a243M3 (p q r a b c _d e f : ℝ) : ℝ :=
  (q - b) * (e * a243K4 p q r a b c + f * b * a243d0 p q r) - e * b * a243d0 p q r * (r - c)

/-- `lam_i = p q W mu_i` (A243). -/
def a243l1 (p q r a b c d e f : ℝ) : ℝ :=
  q * (q + r - 1) * ((d - 1) * p * a243B2 a b c * (q - b)
    + (a - p) * a243A4 a c * e * a243d0 p q r) - p ^ 2 * a243M3 p q r a b c d e f
def a243l2 (p q r _a b _c _d _e _f : ℝ) : ℝ := p * q * (q + r - 1) * (q - b)
def a243l3 (p q r a b c d e f : ℝ) : ℝ := p * a243M3 p q r a b c d e f
def a243l4 (p q r _a _b _c _d e _f : ℝ) : ℝ := p * q * (q + r - 1) * (e * a243d0 p q r)

def a243sgm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, -1], ![1 - d, -e, -f], ![p, q, r - 1], ![p - a, q - b, r - c]]
def a243rhm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![p, 0, q + r - 1], ![p * a243B2 a b c, b * a243d0 p q r, a243K4 p q r a b c],
    ![p, 0, q + r - 1], ![a + c - 1, b, 0]]
def a243mus (p q r a b c d e f : ℝ) : Fin 4 → ℝ :=
  ![a243l1 p q r a b c d e f, a243l2 p q r a b c d e f, a243l3 p q r a b c d e f,
    a243l4 p q r a b c d e f]

/-- `N_ii = sum_k lam_k sigma_ki rho_ki`. -/
def a243Nd (p q r a b c d e f : ℝ) (i : Fin 3) : ℝ :=
  ∑ k, a243mus p q r a b c d e f k * (a243sgm p q r a b c d e f k i * a243rhm p q r a b c d e f k i)
/-- `N_ij = sum_k lam_k (sigma_ki rho_kj + sigma_kj rho_ki)`. -/
def a243No (p q r a b c d e f : ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, a243mus p q r a b c d e f k * (a243sgm p q r a b c d e f k i * a243rhm p q r a b c d e f k j
    + a243sgm p q r a b c d e f k j * a243rhm p q r a b c d e f k i)

def a243row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

def a243rowk (p q r a b c d e f : ℝ) (k : Fin 4) (g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  a243row (a243sgm p q r a b c d e f k 0) (a243sgm p q r a b c d e f k 1)
    (a243sgm p q r a b c d e f k 2)
    (a243rhm p q r a b c d e f k 0) (a243rhm p q r a b c d e f k 1) (a243rhm p q r a b c d e f k 2)
    g00 g11 g22 g01 g02 g12

lemma a243N00_zero (p q r a b c d e f : ℝ) : a243Nd p q r a b c d e f 0 = 0 := by
  simp only [a243Nd, Fin.sum_univ_four, a243mus, a243sgm, a243rhm, a243l1, a243l2, a243l3, a243l4,
    a243M3, a243K4, a243d0, a243A4, a243B2]
  simp
  ring

lemma a243N11_zero (p q r a b c d e f : ℝ) : a243Nd p q r a b c d e f 1 = 0 := by
  simp only [a243Nd, Fin.sum_univ_four, a243mus, a243sgm, a243rhm, a243l1, a243l2, a243l3, a243l4,
    a243M3, a243K4, a243d0, a243A4, a243B2]
  simp
  ring

lemma a243N12_zero (p q r a b c d e f : ℝ) : a243No p q r a b c d e f 1 2 = 0 := by
  simp only [a243No, Fin.sum_univ_four, a243mus, a243sgm, a243rhm, a243l1, a243l2, a243l3, a243l4,
    a243M3, a243K4, a243d0, a243A4, a243B2]
  simp
  ring

theorem a243core (p q r a b c d e f g00 g11 g22 g01 g02 g12 : ℝ)
    (m1 : 0 ≤ a243l1 p q r a b c d e f) (m2 : 0 ≤ a243l2 p q r a b c d e f)
    (m3 : 0 ≤ a243l3 p q r a b c d e f) (m4 : 0 ≤ a243l4 p q r a b c d e f)
    (hN22 : a243Nd p q r a b c d e f 2 < 0) (hN01 : 0 ≤ a243No p q r a b c d e f 0 1)
    (hN02 : 0 ≤ a243No p q r a b c d e f 0 2)
    (r0 : 0 ≤ a243rowk p q r a b c d e f 0 g00 g11 g22 g01 g02 g12)
    (r1 : 0 ≤ a243rowk p q r a b c d e f 1 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ a243rowk p q r a b c d e f 2 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ a243rowk p q r a b c d e f 3 g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  refine sign_pattern_leaf (fun k => a243rowk p q r a b c d e f k g00 g11 g22 g01 g02 g12)
    (a243mus p q r a b c d e f) ?_ ?_ (a243Nd p q r a b c d e f 0) (a243Nd p q r a b c d e f 1)
    (a243Nd p q r a b c d e f 2) (a243No p q r a b c d e f 0 1) (a243No p q r a b c d e f 0 2)
    (a243No p q r a b c d e f 1 2) g00 g11 g22 g01 g02 g12 ?_ (a243N00_zero _ _ _ _ _ _ _ _ _).le
    (a243N11_zero _ _ _ _ _ _ _ _ _).le hN22.le hN01 hN02 (a243N12_zero _ _ _ _ _ _ _ _ _).ge
    (by rw [a243N00_zero, a243N11_zero]; linarith) p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simpa
  · intro j; fin_cases j <;> simpa [a243mus]
  · simp only [Fin.sum_univ_four, a243Nd, a243No, a243rowk, a243row, a243mus]
    ring

/-! ## Y layer -/

lemma a243row_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = a243row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a243row, hs 1 0, hs 2 0, hs 2 1]
  ring

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

lemma a243_dB2 (H : Facts Y s t) :
    -Minimality.HeadRowsC0234.dB2 Y = Y 4 0 + Y 4 1 + Y 4 2 - 1 := by
  simp only [Minimality.HeadRowsC0234.dB2, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  ring

end Ylayer

/-- The four rows, the OB1 signs, and the multiplier / `N` literals contradict `not Rupert`. -/
theorem tail_ob1_rupert_A243 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- R1 and P36 (shared hypotheses; Lam >= 0 versions)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    -- R3Q
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    -- C0234B
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * (-Minimality.HeadRowsC0234.dB2 Y))
    (h52 : Y 5 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * ((-Minimality.HeadRowsC0234.dB2 Y) - (-Minimality.HeadRowsC0234.dB5 Y)))
    (h41 : 0 < Y 4 2 * Minimality.HeadRowsC0234.dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    -- multiplier literals and N literals (lam_i = p q W mu_i)
    (m1 : 0 ≤ a243l1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m2 : 0 ≤ a243l2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m3 : 0 ≤ a243l3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m4 : 0 ≤ a243l4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (hN22 : a243Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0)
    (hN01 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1)
    (hN02 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := Minimality.LamZeroRows.pstar_ge_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot
  have rb := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hw hg hQ E hE hnot
  have rc := Minimality.LamZeroRows.pstar36_ge_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot
  have rd := Minimality.HeadRowsC0234.c0234b_of_not_rupert H hA4 hc hAW h42 h52 h41 E hE hnot
  have hs := gram_symm239 E
  have hb := a243_dB2 H
  rw [a243row_eq _ hs] at ra rb rc rd
  refine a243core (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
    _ _ _ _ _ _ m1 m2 m3 m4 hN22 hN01 hN02 ?_ ?_ ?_ ?_
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12
  · convert ra using 2 <;> simp [a243rowk, a243sgm, a243rhm, a243row, H.hY0, H.hY6]
  · convert rb using 2 <;> simp [a243rowk, a243sgm, a243rhm, a243row, a243B2, a243K4, a243d0,
      H.hY0] <;> ring
  · convert rc using 2 <;> simp [a243rowk, a243sgm, a243rhm, a243row, H.hY6] <;> ring
  · convert rd using 2 <;> simp [a243rowk, a243sgm, a243rhm, a243row] <;> ring


/-! ## Corollary A243': lam2, lam4 >= 0 are automatic from q > b -/

theorem tail_ob1_rupert_A243' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * (-Minimality.HeadRowsC0234.dB2 Y))
    (h52 : Y 5 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * ((-Minimality.HeadRowsC0234.dB2 Y) - (-Minimality.HeadRowsC0234.dB5 Y)))
    (h41 : 0 < Y 4 2 * Minimality.HeadRowsC0234.dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    (hv : Y 4 1 < Y 3 1)
    (m1 : 0 ≤ a243l1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m3 : 0 ≤ a243l3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (hN22 : a243Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0)
    (hN01 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1)
    (hN02 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  have hp := H.p30
  have hq := H.p31
  have he := H.p51
  have hd0 : 0 < a243d0 (Y 3 0) (Y 3 1) (Y 3 2) := by unfold a243d0; linarith
  have hqv : 0 < Y 3 1 - Y 4 1 := sub_pos.2 hv
  have m2 : 0 ≤ a243l2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    unfold a243l2
    exact (mul_pos (mul_pos (mul_pos hp hq) hw) hqv).le
  have m4 : 0 ≤ a243l4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    unfold a243l4
    exact (mul_pos (mul_pos (mul_pos hp hq) hw) (mul_pos he hd0)).le
  exact tail_ob1_rupert_A243 H hw hq1 hXi hLam hOm1 hg hQ hA4 hc hAW h42 h52 h41 m1 m2 m3 m4
    hN22 hN01 hN02 E hE o01 o02 o12

/-! ## Corollary A243'': lam3 >= 0 and N01 >= 0 from d4, d5 <= d0 and b <= t e c -/

lemma a243_M3_eq1 (p q r a b c d e f s t : ℝ) (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    a243M3 p q r a b c d e f = e * a243K4 p q r a b c * (q - b)
      - (s - 1) * b * a243d0 p q r * (c * e - b * f) := by
  subst hp hq hr; simp only [a243M3, a243K4, a243d0]; ring

lemma a243_M3_eq3 (p q r a b c d e f s t : ℝ) (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    a243M3 p q r a b c d e f =
      t * e ^ 2 * (c - 1) * (a243d0 p q r - (a * (q + r - 1) - p * (b + c - 1)))
      + t * b * e * (a243d0 p q r - (d * (q + r - 1) - p * (e + f - 1)))
      + (s - 1) * b ^ 2 * f * a243d0 p q r
      + e * (t * e * c - b) * (a * (q + r - 1) - p * (b + c - 1)) := by
  subst hp hq hr; simp only [a243M3, a243K4, a243d0]; ring

lemma a243_No01_eq (p q r a b c d e f s t : ℝ) (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    a243No p q r a b c d e f 0 1 = p * q * a243d0 p q r *
      (a243M3 p q r a b c d e f + (q + r - 1) * (s - 1) * b * (e * (a + c - 1) - b * (d + f - 1))) := by
  subst hp hq hr
  simp only [a243No, Fin.sum_univ_four, a243mus, a243sgm, a243rhm, a243l1, a243l2, a243l3, a243l4,
    a243M3, a243K4, a243d0, a243A4, a243B2]
  simp
  ring

section Y2
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

lemma a243_coords (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
    Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  have h0 := congrFun H.hx3 0
  have h1 := congrFun H.hx3 1
  have h2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at h0 h1 h2
  simp at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

lemma a243_dets (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det = a243d0 (Y 3 0) (Y 3 1) (Y 3 2) ∧
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
      = Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) ∧
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
      = Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) ∧
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 ∧
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
      = Y 5 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2 - 1) ∧
    (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      a243d0 (Y 3 0) (Y 3 1) (Y 3 2) * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2)
      - (Y 3 1 + Y 3 2 - 1) * (Y 5 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [a243d0, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] <;> ring

end Y2

theorem tail_ob1_rupert_A243'' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1)
    (hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (h42 : Y 4 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * (-Minimality.HeadRowsC0234.dB2 Y))
    (h52 : Y 5 2 * Minimality.HeadRowsC0234.dg Y
      < Y 3 2 * ((-Minimality.HeadRowsC0234.dB2 Y) - (-Minimality.HeadRowsC0234.dB5 Y)))
    (h41 : 0 < Y 4 2 * Minimality.HeadRowsC0234.dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    (hv : Y 4 1 < Y 3 1)
    (hd4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
      ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hd5 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
      ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det)
    (hte : Y 4 1 ≤ t * Y 5 1 * Y 4 2)
    (m1 : 0 ≤ a243l1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (hN22 : a243Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0)
    (hN02 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  obtain ⟨e30, e31, e32⟩ := a243_coords H
  obtain ⟨dd0, dd4, dd5, da1, da6, dLam⟩ := a243_dets H
  have hp := H.p30
  have hq := H.p31
  have he := H.p51
  have hb := H.p41
  have hf := H.p52
  have ht := H.ht
  have hd0 : 0 < a243d0 (Y 3 0) (Y 3 1) (Y 3 2) := by unfold a243d0; linarith
  have ha1 : 0 < Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 := by rw [← da1]; exact H.a1
  have ha6 : 0 < Y 5 1 * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2 - 1) := by
    rw [← da6]; exact H.a6
  have hd4p : 0 < Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
    rw [← dd4]; exact H.d4
  rw [dd0, dd4] at hd4
  rw [dd0, dd5] at hd5
  have hLam0 := hLam
  rw [dLam] at hLam
  have hK4 : 0 < a243K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) := by
    unfold a243K4; nlinarith
  have hM3 : 0 ≤ a243M3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    by_cases hs : s ≤ 1
    · rw [a243_M3_eq1 _ _ _ _ _ _ _ _ _ s t e30 e31 e32]
      have h1 := mul_pos (mul_pos he hK4) (sub_pos.2 hv)
      have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hs) hb.le) (mul_pos hd0 ha1).le
      nlinarith
    · push Not at hs
      rw [a243_M3_eq3 _ _ _ _ _ _ _ _ _ s t e30 e31 e32]
      have hc1 : 0 < Y 4 2 - 1 := sub_pos.2 hc
      have t1 := mul_nonneg (mul_nonneg (mul_pos ht (pow_pos he 2)).le hc1.le) (sub_nonneg.2 hd4)
      have t2 := mul_nonneg (mul_pos (mul_pos ht hb) he).le (sub_nonneg.2 hd5)
      have t3 := mul_nonneg (mul_nonneg (sub_pos.2 hs).le (pow_pos hb 2).le) (mul_pos hf hd0).le
      have hte' : 0 ≤ t * Y 5 1 * Y 4 2 - Y 4 1 := sub_nonneg.2 hte
      have t4 := mul_nonneg (mul_nonneg he.le (by nlinarith : 0 ≤ t * Y 5 1 * Y 4 2 - Y 4 1))
        hd4p.le
      nlinarith
  have m3 : 0 ≤ a243l3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) :=
    mul_nonneg hp.le hM3
  have hN01 : 0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1 := by
    rw [a243_No01_eq _ _ _ _ _ _ _ _ _ s t e30 e31 e32]
    refine mul_nonneg (mul_pos (mul_pos hp hq) hd0).le ?_
    by_cases hs : s ≤ 1
    · rw [a243_M3_eq1 _ _ _ _ _ _ _ _ _ s t e30 e31 e32]
      have h1 := mul_pos (mul_pos he hK4) (sub_pos.2 hv)
      have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hs) hb.le) hLam
      simp only [a243d0] at hLam h2 ⊢
      nlinarith
    · push Not at hs
      have h3 := mul_nonneg (mul_nonneg (mul_nonneg hw.le (sub_pos.2 hs).le) hb.le) ha6.le
      linarith
  exact tail_ob1_rupert_A243' H hw hq1 hXi hLam0 hOm1 hg hQ hA4 hc hAW h42 h52 h41 hv m1 m3
    hN22 hN01 hN02 E hE o01 o02 o12


/-! ## Satisfiability: exact shape `s205M205_000664` (closers.shapes) -/

noncomputable def a243Y0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![133123643503/500000000000, 338907130723/250000000000, 2301550467587/500000000000],
    ![444569/1000000, 125731/1000000, 17343/6250],
    ![503553/500000, 57541/125000, 164251/500000], ![0, 0, 1]]

lemma a243_facts_Y0 : Facts a243Y0 (338499/250000) (2575097/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [a243Y0] <;> norm_num)
  | (simp [a243Y0, Matrix.det_fin_three]; try norm_num)

open Minimality.HeadRowsC0234 in
theorem tail_A243_hyps_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 1 ∧
        0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
        0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
        0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) ∧
      ((Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0 ∧
        0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
          t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))) ∧
      (0 < Y 4 0 + Y 4 2 - 1 ∧ 1 < Y 4 2 ∧
        Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
        Y 4 2 * dg Y < Y 3 2 * (-dB2 Y) ∧
        Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)) ∧
        0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2)) ∧
      (Y 4 1 < Y 3 1 ∧
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
          ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det ∧
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
          ≤ (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det ∧
        Y 4 1 ≤ t * Y 5 1 * Y 4 2) ∧
      (0 ≤ a243l1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ a243l2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ a243l3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ a243l4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       a243Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0 ∧
       0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1 ∧
       0 ≤ a243No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2) := by
  refine ⟨a243Y0, _, _, a243_facts_Y0, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  (try simp [a243Y0, dg, dB2, dB5, dE0, Matrix.det_fin_three,
    a243l1, a243l2, a243l3, a243l4, a243M3, a243K4, a243d0, a243A4, a243B2, a243Nd, a243No,
    a243mus, a243sgm, a243rhm, Fin.sum_univ_four]) <;>
  (try norm_num)

end Minimality.TailLeafA243

