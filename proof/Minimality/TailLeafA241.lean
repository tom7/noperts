module

public import Minimality.SignPatternLeaf
public import Minimality.TailRowsES
public import Minimality.TailRowsB

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailLeafA241

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf

/-! ## Real-variable layer (p q r = x3, a b c = x4, d e f = x5) -/

/-- `F1 = d r - f p`. -/
def F1r (p _q r _a _b _c d _e f : ℝ) : ℝ := d * r - f * p
/-- `F0 = (e-1) r - f (q-1) + F1`. -/
def F0r (p q r a b c d e f : ℝ) : ℝ := (e - 1) * r - f * (q - 1) + F1r p q r a b c d e f
/-- `F6 = d (q+r-1) - p (e+f-1)`. -/
def F6r (p q r a b c d e f : ℝ) : ℝ := d * (q + r - 1) - p * (e + f - 1)
/-- `rho3 = n_E x n_G`. -/
def r3x (p q r a b c d e f : ℝ) : ℝ :=
  (a + b + c - 1) * F1r p q r a b c d e f - (a + c - 1) * F6r p q r a b c d e f
def r3y (p q r a b c d e f : ℝ) : ℝ := b * (F0r p q r a b c d e f - F6r p q r a b c d e f)
def r3z (p q r a b c d e f : ℝ) : ℝ :=
  (a + c - 1) * F0r p q r a b c d e f - (a + b + c - 1) * F1r p q r a b c d e f

/-- Multipliers of A241 (u = a-p, v = q-b, w = r-c, K1 = w(e-1)+f v, W = q+r-1). -/
def mu1 (p q r a b c d e f : ℝ) : ℝ :=
  p * r3y p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
  + (q + r - 1) * r3x p q r a b c d e f * (r - c) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
  - (q + r - 1) * r3y p q r a b c d e f * (a - p) * F1r p q r a b c d e f
def mu2 (p q r a b c d e f : ℝ) : ℝ :=
  f * (q - b) * (r3x p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
    + r3y p q r a b c d e f * (a - p) * (F6r p q r a b c d e f - F1r p q r a b c d e f))
def mu3 (p q r a b c d e f : ℝ) : ℝ :=
  f * (p * (q - b) ^ 2 * (F0r p q r a b c d e f - F1r p q r a b c d e f)
    - (q + r - 1) * (a - p) * ((r - c) * (F6r p q r a b c d e f - F1r p q r a b c d e f)
      + (q - b) * F1r p q r a b c d e f))
def mu4 (p q r a b c d e f : ℝ) : ℝ :=
  (q + r - 1) * r3x p q r a b c d e f * ((r - c) * (e - 1) + f * (q - b))
  + p * r3y p q r a b c d e f * (q - b) * (e - 1)
  - (q + r - 1) * r3y p q r a b c d e f * d * (a - p)

/-- Row vectors `sigma_k`, `rho_k` (rows E2s, C0234A, C0526, C0234T) and multipliers. -/
def sgm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![d, e - 1, f], ![1, -1, 0], ![-1, 0, 1], ![p - a, q - b, r - c]]
def rhm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![a - p, b - q, c - r], ![p, q + r - 1, 0],
    ![r3x p q r a b c d e f, r3y p q r a b c d e f, r3z p q r a b c d e f],
    ![F1r p q r a b c d e f, F0r p q r a b c d e f - F1r p q r a b c d e f, 0]]
def mus (p q r a b c d e f : ℝ) : Fin 4 → ℝ :=
  ![mu1 p q r a b c d e f, mu2 p q r a b c d e f, mu3 p q r a b c d e f, mu4 p q r a b c d e f]

/-- `N_ij = sum_k mu_k (sigma_k,i rho_k,j + sigma_k,j rho_k,i)` (i<j), `N_ii = sum_k mu_k sigma_ki rho_ki`. -/
def Nd (p q r a b c d e f : ℝ) (i : Fin 3) : ℝ :=
  ∑ k, mus p q r a b c d e f k * (sgm p q r a b c d e f k i * rhm p q r a b c d e f k i)
def No (p q r a b c d e f : ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, mus p q r a b c d e f k * (sgm p q r a b c d e f k i * rhm p q r a b c d e f k j
    + sgm p q r a b c d e f k j * rhm p q r a b c d e f k i)

/-- A row `(G sigma) . rho` for symmetric `G`, as a linear form in the Gram entries. -/
def row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

def rowk (p q r a b c d e f : ℝ) (k : Fin 4) (g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  row (sgm p q r a b c d e f k 0) (sgm p q r a b c d e f k 1) (sgm p q r a b c d e f k 2)
    (rhm p q r a b c d e f k 0) (rhm p q r a b c d e f k 1) (rhm p q r a b c d e f k 2)
    g00 g11 g22 g01 g02 g12

lemma N00_zero (p q r a b c d e f : ℝ) : Nd p q r a b c d e f 0 = 0 := by
  simp only [Nd, Fin.sum_univ_four, mus, sgm, rhm, mu1, mu2, mu3, mu4, r3x, r3y, r3z, F0r, F1r, F6r]
  simp
  ring

lemma N11_zero (p q r a b c d e f : ℝ) : Nd p q r a b c d e f 1 = 0 := by
  simp only [Nd, Fin.sum_univ_four, mus, sgm, rhm, mu1, mu2, mu3, mu4, r3x, r3y, r3z, F0r, F1r, F6r]
  simp
  ring

lemma N12_zero (p q r a b c d e f : ℝ) : No p q r a b c d e f 1 2 = 0 := by
  simp only [No, Fin.sum_univ_four, mus, sgm, rhm, mu1, mu2, mu3, mu4, r3x, r3y, r3z, F0r, F1r, F6r]
  simp
  ring

/-- Core: the four rows against the OB1 sign pattern. -/
theorem core268 (p q r a b c d e f g00 g11 g22 g01 g02 g12 : ℝ)
    (m1 : 0 ≤ mu1 p q r a b c d e f) (m2 : 0 ≤ mu2 p q r a b c d e f)
    (m3 : 0 ≤ mu3 p q r a b c d e f) (m4 : 0 ≤ mu4 p q r a b c d e f)
    (hN22 : Nd p q r a b c d e f 2 < 0) (hN01 : 0 ≤ No p q r a b c d e f 0 1)
    (hN02 : 0 ≤ No p q r a b c d e f 0 2)
    (r0 : 0 ≤ rowk p q r a b c d e f 0 g00 g11 g22 g01 g02 g12)
    (r1 : 0 ≤ rowk p q r a b c d e f 1 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ rowk p q r a b c d e f 2 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ rowk p q r a b c d e f 3 g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  refine sign_pattern_leaf (fun k => rowk p q r a b c d e f k g00 g11 g22 g01 g02 g12)
    (mus p q r a b c d e f) ?_ ?_ (Nd p q r a b c d e f 0) (Nd p q r a b c d e f 1)
    (Nd p q r a b c d e f 2) (No p q r a b c d e f 0 1) (No p q r a b c d e f 0 2)
    (No p q r a b c d e f 1 2) g00 g11 g22 g01 g02 g12 ?_ (N00_zero _ _ _ _ _ _ _ _ _).le
    (N11_zero _ _ _ _ _ _ _ _ _).le hN22.le hN01 hN02 (N12_zero _ _ _ _ _ _ _ _ _).ge
    (by rw [N00_zero, N11_zero]; linarith) p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simpa
  · intro j; fin_cases j <;> simpa [mus, m1, m2, m3, m4]
  · simp only [Fin.sum_univ_four, Nd, No, rowk, row, mus]
    ring

/-! ## Y layer -/

lemma row_eq' (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, row, hs 1 0, hs 2 0, hs 2 1]
  ring

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

lemma dF1_eq (H : Facts Y s t) :
    Minimality.TailRowsEG.dF Y 1 = F1r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) := by
  simp only [Minimality.TailRowsEG.dF, F1r, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]
  ring
lemma dF0_eq (H : Facts Y s t) :
    Minimality.TailRowsEG.dF Y 0 = F0r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) := by
  simp only [Minimality.TailRowsEG.dF, F0r, F1r, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2]
  ring
lemma dF6_eq (H : Facts Y s t) :
    Minimality.TailRowsEG.dF Y 6 = F6r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) := by
  simp only [Minimality.TailRowsEG.dF, F6r, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
  ring
lemma dBk2_eq (H : Facts Y s t) :
    -Minimality.TailRowsEG.dBk Y 2 = Y 4 0 + Y 4 1 + Y 4 2 - 1 := by
  simp only [Minimality.TailRowsEG.dBk, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  ring

lemma rho3_coords (H : Facts Y s t) :
    Minimality.TailRowsEG.rho3 Y 0 = r3x (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) ∧
    Minimality.TailRowsEG.rho3 Y 1 = r3y (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) ∧
    Minimality.TailRowsEG.rho3 Y 2 = r3z (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2)
      (Y 5 0) (Y 5 1) (Y 5 2) := by
  have h1 := dF1_eq H
  have h0 := dF0_eq H
  have h6 := dF6_eq H
  have hb := dBk2_eq H
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [Minimality.TailRowsEG.rho3, Minimality.TailRowsEG.A4, r3x, r3y, r3z, h1, h0, h6, hb,
    show Minimality.TailRowsEG.dBk Y 2 = -(Y 4 0 + Y 4 1 + Y 4 2 - 1) by linarith]

end Ylayer

/-- The four rows, the OB1 signs, and the multiplier / `N` literals contradict `not Rupert`. -/
theorem tail_ob1_rupert_A241 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- E2s
    (hs1 : 1 < s) (hw0 : Y 3 0 < Y 4 0) (hw2 : Y 4 2 < Y 3 2)
    (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * Minimality.HeadRowsC0234.dA2 Y + Y 3 2 * Minimality.HeadRowsC0234.dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * Minimality.HeadRowsC0234.dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * Minimality.HeadRowsC0234.dH5 Y
      + Minimality.HeadRowsC0234.dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH4 Y)
      < Y 4 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH5 Y))
    -- C0526
    (ht1 : t < 1) (hg : Minimality.TailRow2346.dg Y < 0)
    (hF : Minimality.TailRowsEG.dF Y 6 < Minimality.TailRowsEG.dF Y 4)
    (h3c : 0 < (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
      - Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 6)
    (h3d : 0 < Minimality.TailRow2346.dA6 Y
        * (Minimality.TailRowsEG.dF Y 0 - Minimality.TailRowsEG.dF Y 1)
      - Y 4 1 * Minimality.TailRowsEG.dF Y 0)
    -- C0234T
    (c1 : Minimality.TailRowsEG.dF Y 1 < Minimality.TailRowsEG.dF Y 0)
    (c2 : (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
      < Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 0)
    (c3 : 0 < Y 4 2 * Minimality.TailRowsEG.dF Y 0
      + Y 3 2 * (Minimality.TailRowsEG.dF Y 4 - Minimality.TailRowsEG.dF Y 0))
    (c4 : 0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 1 + Y 3 2 * Minimality.TailRowsEG.dF Y 4)
    (c5 : 0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 6
      + Minimality.TailRowsEG.dF Y 4 * (Y 3 2 - 1))
    (c6 : Y 5 2 < Y 3 2)
    -- multiplier literals and N literals
    (m1 : 0 ≤ mu1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m2 : 0 ≤ mu2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m3 : 0 ≤ mu3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (m4 : 0 ≤ mu4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (hN22 : Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0)
    (hN01 : 0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1)
    (hN02 : 0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := Minimality.TailRowsES.e2_of_not_rupert_of_s H hs1 hw0 hw2 hx2 E hE hnot
  have rb := Minimality.HeadRowsC0234.c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rc := Minimality.TailRowsEG.c0526_of_not_rupert H ht1 hg hF h3c h3d E hE hnot
  have rd := Minimality.TailRowsB.c0234t_of_not_rupert H c1 c2 c3 c4 c5 c6 E hE hnot
  have hs := gram_symm239 E
  obtain ⟨q0, q1, q2⟩ := rho3_coords H
  rw [row_eq' _ hs] at ra rb rc rd
  have d1 := dF1_eq H
  have d0 := dF0_eq H
  refine core268 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
    _ _ _ _ _ _ m1 m2 m3 m4 hN22 hN01 hN02 ?_ ?_ ?_ ?_
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12
  · convert ra using 2 <;> simp [rowk, sgm, rhm, row, H.hY2] <;> ring
  · convert rb using 2 <;> simp [rowk, sgm, rhm, row, H.hY0, H.hY2] <;> ring
  · convert rc using 2 <;> simp [rowk, sgm, rhm, row, H.hY0, H.hY6, q0, q1, q2] <;> ring
  · convert rd using 2 <;> simp [rowk, sgm, rhm, row, Minimality.TailRowsB.rhoT3, d1, d0] <;> ring


/-! ## Satisfiability: the exact shape `s205B205_001401` (closers.shapes) -/

noncomputable def Y0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![24605436879/62500000000, 91930257929/15625000000, 655638651753/250000000000],
    ![937697/1000000, 600429/500000, 472653/500000],
    ![24119/50000, 46591/12500, 154101/200000], ![0, 0, 1]]

lemma facts_Y0 : Facts Y0 (31523/15625) (232129/250000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Y0] <;> norm_num)
  | (simp [Y0, Matrix.det_fin_three]; try norm_num)

open Minimality.TailRowsEG Minimality.TailRow2346 in
theorem tail_A241_hyps_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (1 < s ∧ Y 3 0 < Y 4 0 ∧ Y 4 2 < Y 3 2 ∧
        0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
        Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
        0 < (1 - Y 3 2) * Minimality.HeadRowsC0234.dA2 Y + Y 3 2 * Minimality.HeadRowsC0234.dA6 Y ∧
        0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * Minimality.HeadRowsC0234.dH4 Y ∧
        0 < (Y 4 2 - Y 3 2) * Minimality.HeadRowsC0234.dH5 Y
          + Minimality.HeadRowsC0234.dH4 Y * (Y 3 2 - Y 5 2) ∧
        Y 5 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH4 Y)
          < Y 4 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH5 Y)) ∧
      (t < 1 ∧ Minimality.TailRow2346.dg Y < 0 ∧
        Minimality.TailRowsEG.dF Y 6 < Minimality.TailRowsEG.dF Y 4 ∧
        0 < (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
          - Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 6 ∧
        0 < Minimality.TailRow2346.dA6 Y
            * (Minimality.TailRowsEG.dF Y 0 - Minimality.TailRowsEG.dF Y 1)
          - Y 4 1 * Minimality.TailRowsEG.dF Y 0) ∧
      (Minimality.TailRowsEG.dF Y 1 < Minimality.TailRowsEG.dF Y 0 ∧
        (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
          < Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 0 ∧
        0 < Y 4 2 * Minimality.TailRowsEG.dF Y 0
          + Y 3 2 * (Minimality.TailRowsEG.dF Y 4 - Minimality.TailRowsEG.dF Y 0) ∧
        0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 1 + Y 3 2 * Minimality.TailRowsEG.dF Y 4 ∧
        0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 6
          + Minimality.TailRowsEG.dF Y 4 * (Y 3 2 - 1) ∧
        Y 5 2 < Y 3 2) ∧
      (0 ≤ mu1 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ mu2 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ mu3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       0 ≤ mu4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
       Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0 ∧
       0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1 ∧
       0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2) := by
  refine ⟨Y0, _, _, facts_Y0, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  (try simp [Y0, Minimality.HeadRowsC0234.dA2, Minimality.HeadRowsC0234.dA6,
    Minimality.HeadRowsC0234.dH0, Minimality.HeadRowsC0234.dH4, Minimality.HeadRowsC0234.dH5,
    Minimality.TailRow2346.dg, Minimality.TailRow2346.dA6, Minimality.TailRowsEG.dF,
    Minimality.TailRowsEG.dBk, Minimality.TailRowsEG.A4, Matrix.det_fin_three,
    mu1, mu2, mu3, mu4, Nd, No, mus, sgm, rhm, r3x, r3y, r3z, F0r, F1r, F6r, Fin.sum_univ_four]) <;>
  (try norm_num)


/-! ## Corollary: mu1, mu2, mu4 follow from mu3 -/

section drop
variable (p q r a b c d e f : ℝ)

lemma id_mu1 : f * (q - b) ^ 2 * mu1 p q r a b c d e f =
    (q + r - 1) * (r - c) * mu2 p q r a b c d e f + (q - b) * r3y p q r a b c d e f * mu3 p q r a b c d e f := by
  simp only [mu1, mu2, mu3, r3x, r3y, r3z, F0r, F1r, F6r]; ring

lemma id_mu4 : f * (q - b) ^ 2 * (F0r p q r a b c d e f - F1r p q r a b c d e f) * mu4 p q r a b c d e f =
    (q + r - 1) * ((r - c) * (e - 1) + f * (q - b)) * mu2 p q r a b c d e f
      + (e - 1) * (q - b) * r3y p q r a b c d e f * mu3 p q r a b c d e f := by
  simp only [mu1, mu2, mu3, mu4, r3x, r3y, r3z, F0r, F1r, F6r]; ring

lemma id_r3 : r3x p q r a b c d e f * (F0r p q r a b c d e f - F1r p q r a b c d e f)
    - r3y p q r a b c d e f * (F1r p q r a b c d e f - F6r p q r a b c d e f)
    = r3z p q r a b c d e f * (F1r p q r a b c d e f - F6r p q r a b c d e f)
      + F6r p q r a b c d e f * r3y p q r a b c d e f := by
  simp only [r3x, r3y, r3z, F0r, F1r, F6r]; ring

theorem mu_nonneg_of_mu3 (hf : 0 < f) (hW : 0 < q + r - 1) (hu : 0 < a - p)
    (hw : 0 < r - c) (hv : 0 < q - b) (hvu : a - p < q - b) (he : 1 < e)
    (hF01 : F1r p q r a b c d e f < F0r p q r a b c d e f)
    (hx : 0 < r3x p q r a b c d e f) (hy : 0 < r3y p q r a b c d e f) (hz : 0 < r3z p q r a b c d e f)
    (hF6 : 0 < F6r p q r a b c d e f) (m3 : 0 ≤ mu3 p q r a b c d e f) :
    0 ≤ mu1 p q r a b c d e f ∧ 0 ≤ mu2 p q r a b c d e f ∧ 0 ≤ mu4 p q r a b c d e f := by
  have hd : 0 < F0r p q r a b c d e f - F1r p q r a b c d e f := sub_pos.2 hF01
  have hin : 0 < r3x p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
      + r3y p q r a b c d e f * (a - p) * (F6r p q r a b c d e f - F1r p q r a b c d e f) := by
    by_cases h : F1r p q r a b c d e f ≤ F6r p q r a b c d e f
    · have := mul_nonneg (mul_pos hy hu).le (sub_nonneg.2 h)
      have := mul_pos (mul_pos hx hv) hd
      linarith
    · have h' : 0 < F1r p q r a b c d e f - F6r p q r a b c d e f := sub_pos.2 (not_le.1 h)
      have key := id_r3 p q r a b c d e f
      have e1 : r3x p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
          + r3y p q r a b c d e f * (a - p) * (F6r p q r a b c d e f - F1r p q r a b c d e f)
          = (q - b) * (r3z p q r a b c d e f * (F1r p q r a b c d e f - F6r p q r a b c d e f)
              + F6r p q r a b c d e f * r3y p q r a b c d e f)
            + ((q - b) - (a - p)) * r3y p q r a b c d e f
              * (F1r p q r a b c d e f - F6r p q r a b c d e f) := by
        linear_combination (q - b) * key
      rw [e1]
      have := mul_pos hv (add_pos (mul_pos hz h') (mul_pos hF6 hy))
      have := mul_pos (mul_pos (sub_pos.2 hvu) hy) h'
      linarith
  have hm2 : 0 ≤ mu2 p q r a b c d e f := by
    have : mu2 p q r a b c d e f = f * (q - b) * (r3x p q r a b c d e f * (q - b)
        * (F0r p q r a b c d e f - F1r p q r a b c d e f) + r3y p q r a b c d e f * (a - p)
        * (F6r p q r a b c d e f - F1r p q r a b c d e f)) := rfl
    rw [this]; exact (mul_pos (mul_pos hf hv) hin).le
  have hfv : 0 < f * (q - b) ^ 2 := mul_pos hf (pow_pos hv 2)
  refine ⟨?_, hm2, ?_⟩
  · have h := id_mu1 p q r a b c d e f
    have : 0 ≤ f * (q - b) ^ 2 * mu1 p q r a b c d e f := by
      rw [h]
      have := mul_nonneg (mul_pos hW hw).le hm2
      have := mul_nonneg (mul_pos hv hy).le m3
      linarith
    exact (mul_nonneg_iff_of_pos_left hfv).1 this
  · have h := id_mu4 p q r a b c d e f
    have hK : 0 < (r - c) * (e - 1) + f * (q - b) :=
      add_pos (mul_pos hw (sub_pos.2 he)) (mul_pos hf hv)
    have : 0 ≤ (f * (q - b) ^ 2 * (F0r p q r a b c d e f - F1r p q r a b c d e f)) * mu4 p q r a b c d e f := by
      rw [h]
      have := mul_nonneg (mul_pos hW hK).le hm2
      have := mul_nonneg (mul_pos (mul_pos (sub_pos.2 he) hv) hy).le m3
      linarith
    exact (mul_nonneg_iff_of_pos_left (mul_pos hfv hd)).1 this
end drop

theorem tail_ob1_rupert_A241' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- E2s
    (hs1 : 1 < s) (hw0 : Y 3 0 < Y 4 0) (hw2 : Y 4 2 < Y 3 2)
    (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * Minimality.HeadRowsC0234.dA2 Y + Y 3 2 * Minimality.HeadRowsC0234.dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * Minimality.HeadRowsC0234.dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * Minimality.HeadRowsC0234.dH5 Y
      + Minimality.HeadRowsC0234.dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH4 Y)
      < Y 4 2 * (Minimality.HeadRowsC0234.dH0 Y - Minimality.HeadRowsC0234.dH5 Y))
    -- C0526
    (ht1 : t < 1) (hg : Minimality.TailRow2346.dg Y < 0)
    (hF : Minimality.TailRowsEG.dF Y 6 < Minimality.TailRowsEG.dF Y 4)
    (h3c : 0 < (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
      - Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 6)
    (h3d : 0 < Minimality.TailRow2346.dA6 Y
        * (Minimality.TailRowsEG.dF Y 0 - Minimality.TailRowsEG.dF Y 1)
      - Y 4 1 * Minimality.TailRowsEG.dF Y 0)
    -- C0234T
    (c1 : Minimality.TailRowsEG.dF Y 1 < Minimality.TailRowsEG.dF Y 0)
    (c2 : (-Minimality.TailRowsEG.dBk Y 2) * Minimality.TailRowsEG.dF Y 1
      < Minimality.TailRowsEG.A4 Y * Minimality.TailRowsEG.dF Y 0)
    (c3 : 0 < Y 4 2 * Minimality.TailRowsEG.dF Y 0
      + Y 3 2 * (Minimality.TailRowsEG.dF Y 4 - Minimality.TailRowsEG.dF Y 0))
    (c4 : 0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 1 + Y 3 2 * Minimality.TailRowsEG.dF Y 4)
    (c5 : 0 < (Y 4 2 - Y 3 2) * Minimality.TailRowsEG.dF Y 6
      + Minimality.TailRowsEG.dF Y 4 * (Y 3 2 - 1))
    (c6 : Y 5 2 < Y 3 2)
    -- multiplier literals and N literals
    (hq : 1 < Y 3 1) (hv : Y 4 1 < Y 3 1)
    (m3 : 0 ≤ mu3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
    (hN22 : Nd (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 2 < 0)
    (hN01 : 0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 1)
    (hN02 : 0 ≤ No (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) 0 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  have hF1 : 0 < Minimality.TailRowsEG.dF Y 1 := H.f1
  have hF6 : 0 < Minimality.TailRowsEG.dF Y 6 := H.f6
  have hA2 : 0 < Minimality.HeadRowsC0234.dA2 Y := H.a2
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith
  have hF04 : Minimality.TailRowsEG.dF Y 0 - Minimality.TailRowsEG.dF Y 4
      = (1 - t) * Minimality.HeadRowsC0234.dA2 Y := by
    simp only [Minimality.TailRowsEG.dF, Minimality.HeadRowsC0234.dA2, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
      H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e30, e31, e32]; ring
  have d1 := dF1_eq H
  have d0 := dF0_eq H
  have d6 := dF6_eq H
  have hb := dBk2_eq H
  obtain ⟨q0, q1, q2⟩ := rho3_coords H
  have hF6' : 0 < F6r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    rw [← d6]; exact hF6
  have hF1' : 0 < F1r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    rw [← d1]; exact hF1
  have hF01 : F1r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
      < F0r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    rw [← d1, ← d0]; exact c1
  have hx : 0 < r3x (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    have := h3c
    simp only [Minimality.TailRowsEG.A4] at this
    rw [d1, d6, hb] at this
    simpa [r3x] using this
  have hz : 0 < r3z (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    have := c2
    simp only [Minimality.TailRowsEG.A4] at this
    rw [d1, d0, hb] at this
    simp only [r3z]; linarith
  have hy : 0 < r3y (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    have h06 : 0 < F0r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
        - F6r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
      rw [← d0, ← d6]
      have := mul_pos (sub_pos.2 ht1) hA2
      linarith
    exact mul_pos H.p41 h06
  have he : 1 < Y 5 1 := by
    have hid : (Y 5 1 - 1) * Y 3 2 = (F0r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
        - F1r (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2))
        + Y 5 2 * (Y 3 1 - 1) := by simp only [F0r, F1r]; ring
    have h1 : 0 < (Y 5 1 - 1) * Y 3 2 := by
      rw [hid]; have := mul_pos H.p52 (sub_pos.2 hq); linarith
    have := (pos_iff_pos_of_mul_pos h1).2 H.p32
    linarith
  have hvu' : Y 4 0 - Y 3 0 < Y 3 1 - Y 4 1 := by
    have hid : s * ((Y 3 1 - Y 4 1) - (Y 4 0 - Y 3 0)) =
        (s - 1) * (Y 3 1 - 1) + (s - 1) * Y 3 0 + t * (Y 5 0 + Y 5 1 - 1) := by
      linear_combination e31 + e30
    have h1 : 0 < s * ((Y 3 1 - Y 4 1) - (Y 4 0 - Y 3 0)) := by
      rw [hid]
      have := mul_pos (sub_pos.2 hs1) (sub_pos.2 hq)
      have := mul_pos (sub_pos.2 hs1) H.p30
      have := mul_pos H.ht (by linarith [H.p50] : 0 < Y 5 0 + Y 5 1 - 1)
      linarith
    have := (pos_iff_pos_of_mul_pos h1).1 H.hs
    linarith
  have hm := mu_nonneg_of_mu3 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)
    H.p52 hW (sub_pos.2 hw0) (sub_pos.2 hw2) (sub_pos.2 hv) hvu' he hF01 hx hy hz hF6' m3
  exact tail_ob1_rupert_A241 H hs1 hw0 hw2 hx2 hW hr hAW hLam h31 h35 h45 ht1 hg hF h3c h3d c1 c2 c3 c4 c5 c6
    hm.1 hm.2.1 m3 hm.2.2 hN22 hN01 hN02 E hE o01 o02 o12

end Minimality.TailLeafA241
