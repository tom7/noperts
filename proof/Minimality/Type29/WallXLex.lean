module

public import Minimality.Type29.WallPVE
public import Minimality.Type29.WallHKClose

/-!
# Type 29: the lex-view wall `WallXLexN` (Astra A190 §2, case (14))

On the main side with `b ≤ a t`, `p₀ = b(1-k) + e(1-h) < 0`, `1 < b + h` and `c ≤ a`, the lex view
`(X, -Y, -Z)` on the rim `0512` (`U = {2,…,8}`, `Dn = {0,1}`) is a `LexAny29` view.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallXLex

variable {x : Fin 7 → ℝ³}

/-- Strict lexicographic key inequality from a weak first level and a strict second level on ties. -/
theorem lexKey_lt_of {q q2 q3 u v : ℝ³} (h1 : ⟪u, q⟫ ≤ ⟪v, q⟫)
    (h2 : ⟪u, q⟫ = ⟪v, q⟫ → ⟪u, q2⟫ < ⟪v, q2⟫) :
    lexKey u q q2 q3 < lexKey v q q2 q3 := by
  rw [lexKey, lexKey, Prod.Lex.lt_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl (h2 h)

/-- Scalar part: `w = Z.Y - X.Y > 0` from `Y.T ≤ 0`, `U.Y ≥ 0` and the letters. -/
theorem w_pos {a h c e k s t nu v YY : ℝ}
    (ha : h < a) (hh : 0 < h) (hs : 1 < s) (hk : k ≤ c)
    (hsa : h * s < a) (hJ : 0 < t * (1 + c - k) - (s - 1) * e) (hYY : 0 < YY)
    (hYT : 0 ≤ a * (1 + c - k) * nu - h * (1 + c - k) * v + (a - h) * e * YY)
    (hUY : 0 ≤ v - s * nu - t * YY) : 0 < v - nu := by
  by_contra hw
  push Not at hw
  have hg : 0 < 1 + c - k := by linarith
  have hnu : (s - 1) * nu ≤ -(t * YY) := by nlinarith
  have p1 := mul_nonneg (mul_nonneg hg.le hh.le) hUY
  have p2 : 0 ≤ (1 + c - k) * (a - h * s) * (s - 1) := by
    have : 0 < a - h * s := by linarith
    positivity
  have p3 := mul_le_mul_of_nonneg_left hnu (mul_nonneg hg.le (by linarith : (0:ℝ) ≤ a - h * s))
  have p4 := mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (add_nonneg hYT p1)
  have p5 := mul_pos (mul_pos (by linarith : (0:ℝ) < a - h) hJ) hYY
  nlinarith

end Minimality.H29.WallXLex
