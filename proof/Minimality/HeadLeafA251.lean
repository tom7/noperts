module

public import Minimality.SignPatternLeaf
public import Minimality.HeadK06
public import Minimality.HeadRowsD
public import Minimality.HeadRowsB
public import Minimality.HeadRowsC01635

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadLeafA251

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf Minimality.TailFlipFacet Minimality.HeadRowsC Minimality.HeadRowsD
  Minimality.HeadRowsC0234 Minimality.HeadRowsB Minimality.HeadRowsC01635

def l251row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

lemma l251row_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = l251row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l251row, hs 1 0, hs 2 0, hs 2 1]
  ring

/-- Delta_tr = W (r d A16 + (d-1) p a1) - p^2 e a1. -/
def l251D (p q r d e A a1 : ℝ) : ℝ := (q + r - 1) * (r * d * A + (d - 1) * p * a1) - p ^ 2 * e * a1

/-- Abstract core.  p q r = x3, d e f = x5, a1, A = a1 - a6. -/
theorem core251 (p q r d e f a1 A g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hq : q < 1) (hW : 0 < q + r - 1) (hr : 0 < r) (he : 0 < e)
    (ha : 0 < a1) (hA : 0 < A) (hF : 0 < r * d - p * f)
    (hD : 0 < l251D p q r d e A a1)
    (hL01 : 0 ≤ l251D p q r d e A a1 + r * A * (p * (1 - e) - d * (1 - q)))
    (hL12 : 0 ≤ r * l251D p q r d e A a1 + p ^ 2 * a1 * (r * (e - 1) + f * (1 - q)))
    (r1 : 0 ≤ l251row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l251row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l251row (-d) (1 - e) (-f) A 0 (-a1) g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hq' : 0 < 1 - q := by linarith
  have hm1 : 0 ≤ p * (d - 1) * a1 + r * d * A := by
    by_contra h
    push Not at h
    have : (q + r - 1) * (p * (d - 1) * a1 + r * d * A) = l251D p q r d e A a1 + p ^ 2 * e * a1 := by
      unfold l251D; ring
    nlinarith [mul_nonneg hW.le (neg_nonneg.mpr h.le), mul_pos (mul_pos (pow_pos hp 2) he) ha]
  have hN01 : 0 ≤ p * (l251D p q r d e A a1 + r * A * (p * (1 - e) - d * (1 - q))) :=
    mul_nonneg hp.le hL01
  have hN02 : 0 ≤ p * (r * d - p * f) * (p * a1 + r * A) := by positivity
  refine sign_pattern_leaf3 _ _ _ (p * (d - 1) * a1 + r * d * A) (p ^ 2 * a1) (p ^ 2 * r) r1 r2 r3
    hm1 (by positivity) (by positivity)
    0 (-(1 - q) * l251D p q r d e A a1) 0
    (p * (l251D p q r d e A a1 + r * A * (p * (1 - e) - d * (1 - q))))
    (p * (r * d - p * f) * (p * a1 + r * A))
    (r * l251D p q r d e A a1 + p ^ 2 * a1 * (r * (e - 1) + f * (1 - q)))
    g00 g11 g22 g01 g02 g12 ?_ le_rfl ?_ le_rfl hN01 hN02 hL12 ?_ p00 p11 p22 o01 o02 o12
  · unfold l251row l251D; ring
  · nlinarith [mul_pos hq' hD]
  · nlinarith [mul_pos hq' hD]

/-! ## Y layer -/

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem rows251 (H : Facts Y s t)
    -- C0234C
    (hr : 1 < Y 3 2) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dD Y 5 ≤ dD Y 0)
    (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    -- C0125
    (h16 : aD Y 6 < aD Y 1) (heq : Y 3 1 < Y 5 1) (heb : Y 4 1 < Y 5 1)
    (hE0 : 0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ l251row (Y 3 0) (Y 3 1 - 1) (Y 3 2) (Y 3 0) (Y 3 1 + Y 3 2 - 1) 0
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l251row (Y 5 0 - 1) (Y 5 1) (Y 5 2) (-Y 3 0) (1 - Y 3 1) (-Y 3 2)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l251row (-Y 5 0) (1 - Y 5 1) (-Y 5 2) (aD Y 1 - aD Y 6) 0 (-aD Y 1)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) := by
  have hs := gram_symm239 E
  have ra := c0234c_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rb := c01635a_of_not_rupert H hq hd hconv E hE hnot
  have rc := c0125_of_not_rupert H h16 heq heb hE0 E hE hnot
  rw [l251row_eq _ hs] at ra rb rc
  refine ⟨?_, ?_, ?_⟩
  · convert ra using 2 <;> simp [H.hY2]
  · convert rb using 2 <;> simp [H.hY0, H.hY2]
  · convert rc using 2 <;> simp [H.hY2, rho1a]

end Ylayer

/-- Vertex V_R, multipliers `(p(d-1)a1 + r d A16, p^2 a1, p^2 r)`:
`N00 = N22 = 0`, `N11 = -(1-q) Delta_tr`. -/
theorem head_ob1_rupert_A251 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- C0234C
    (hr : 1 < Y 3 2) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dD Y 5 ≤ dD Y 0)
    (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    -- C0125
    (h16 : aD Y 6 < aD Y 1) (heq : Y 3 1 < Y 5 1) (heb : Y 4 1 < Y 5 1)
    (hE0 : 0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1)
    -- vertex literals
    (hD : 0 < l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1))
    (hL01 : 0 ≤ l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1)
      + Y 3 2 * (aD Y 1 - aD Y 6) * (Y 3 0 * (1 - Y 5 1) - Y 5 0 * (1 - Y 3 1)))
    (hL12 : 0 ≤ Y 3 2 * l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1)
      + Y 3 0 ^ 2 * aD Y 1 * (Y 3 2 * (Y 5 1 - 1) + Y 5 2 * (1 - Y 3 1)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rc⟩ := rows251 H hr hW hAW hLam h31 h35 h45 hq hd hconv h16 heq heb hE0 E hE hnot
  have hF : 0 < Y 3 2 * Y 5 0 - Y 3 0 * Y 5 2 := by
    have := H.f1
    simp [Matrix.det_fin_three, H.hY1, H.hY2, Matrix.vecHead, Matrix.vecTail] at this
    linarith
  have ha : 0 < aD Y 1 := H.a1
  exact core251 (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (Y 5 2) (aD Y 1) (aD Y 1 - aD Y 6) _ _ _ _ _ _
    H.p30 hq hW (by linarith) H.p51 ha (by linarith) hF hD hL01 hL12 ra rb rc
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-! ## Satisfiability: shape `s208headM23518548_000355` (closers8.shapes) -/

noncomputable def l251Y0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![60148128521/125000000000, 348558289431/500000000000, 965764753733/500000000000],
    ![242747/500000, 147753/250000, 1912553/1000000],
    ![222287/250000, 1350697/1000000, 447851/1000000], ![0, 0, 1]]

lemma l251_facts_Y0 : Facts l251Y0 (6191/6250) (41343/500000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l251Y0] <;> norm_num)
  | (simp [l251Y0, Matrix.det_fin_three]; try norm_num)

/-- Every hypothesis of `head_ob1_rupert_A251` (rows and literals) holds at one explicit shape. -/
theorem l251_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (1 < Y 3 2 ∧ 0 < Y 3 1 + Y 3 2 - 1 ∧
       Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
       0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
       0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
       0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
       Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) ∧
      (Y 3 1 < 1 ∧ dD Y 5 ≤ dD Y 0 ∧ Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1) ∧
      (aD Y 6 < aD Y 1 ∧ Y 3 1 < Y 5 1 ∧ Y 4 1 < Y 5 1 ∧
       0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1) ∧
      (0 < l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1) ∧
       0 ≤ l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1)
        + Y 3 2 * (aD Y 1 - aD Y 6) * (Y 3 0 * (1 - Y 5 1) - Y 5 0 * (1 - Y 3 1)) ∧
       0 ≤ Y 3 2 * l251D (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (aD Y 1 - aD Y 6) (aD Y 1)
        + Y 3 0 ^ 2 * aD Y 1 * (Y 3 2 * (Y 5 1 - 1) + Y 5 2 * (1 - Y 3 1))) := by
  refine ⟨l251Y0, _, _, l251_facts_Y0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals (simp [l251Y0, dA2, dA6, dH0, dH4, dH5, dD, aD, l251D, Matrix.det_fin_three])
  all_goals norm_num

end Minimality.HeadLeafA251
