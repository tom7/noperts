module

public import Minimality.Type29.Planes

/-!
# Type 29: the rim 0235 in the plane of the facet 356

Views in the plane of 356: `X U + W C`, `U = x3 - x6`, `C = x5 - x6`.  The first is the line 234/356, `Y1 = P U + Y2 C`; the second is `Yd = ρ Y1 + (T Y2 + δ) C` with
`ρ = k F08 - h F28`, `T = F23` (`F08`, `F28`, `F23`: the convexity quantities `x0F8`, `x2F8`, `x2F3`).
The rows 0, 5 and 0, 2 at `Y1` with the weights `F28 - F08` and `F08` add up to `-ρ U + (ρ + T) C` (no `x4 - x6`), and the row 3, 5 at `Yd` is `U - C`.
The sum of the two is `⟪U, C⟫ (T (P + Y2) + δ) - δ |C|² < 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.Rim0235
open Minimality.H29.Edge34 Minimality.H29.Edge36 Minimality.H29.RimCerts12

section geom
variable {x : Fin 7 → ℝ³}

/-- `row_gen` for all twelve quadrilateral rims. -/
theorem row_gen12 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (m : Fin 12) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < -rimSgn12 m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ -rimSgn12 m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < -rimSgn12 m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) (j : Fin 4) :
    0 ≤ ⟪x (rimPair12 m j).1 - x (rimPair12 m j).2, Y N (v 0) (v 1) (v 2)⟫ := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hW : ConeW (rimSgn12 m) a b h c e k s t ![-v 0, -v 1, -v 2] := by
    intro i
    show 0 ≤ rimSgn12 m i * ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i
    have e : ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i = -ffp a b h c e k s t (v 0) (v 1) (v 2) i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, mul_neg, ← neg_mul]
    rcases hv i with h | h
    exacts [h.le, h.1]
  have hI : ConeS (rimSgn12 m) a b h c e k s t ![-(K * v 0 + d 0), -(K * v 1 + d 1), -(K * v 2 + d 2)] := by
    intro i
    show 0 < rimSgn12 m i * ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i
    have e : ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i =
        -(K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e]
    have := hKi i
    linarith
  have r := weak_rows12 N hN ha2 hb0 L m hI hW j
  have e1 : Y N (-v 0) (-v 1) (-v 2) = -Y N (v 0) (v 1) (v 2) := by unfold Y; module
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

end geom

end Minimality.H29.Rim0235
