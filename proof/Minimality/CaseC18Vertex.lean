module

public import Mathlib.Analysis.Convex.KreinMilman
public import Minimality.CaseC18Bridge
public import Minimality.RobustAxis

@[expose] public section

/-!
# Type 18, acute case (c): the vertex crossing `V` as a closing at a vertex view
(`FEWER-FACES-PROOFS.md` §27, continued (3) §0, §27, continued (4) 27.51)

`Frame7.rupert_vertex`: Theorem 18.1 in its tie form at a vertex view given in frame
coordinates (`isRupert_of_vertexView_robust`): a rim cycle `c` with strictly positive screen tests,
the remaining points either strictly inside or middles over a side, robustly unimodal depths and
no horizontal double normal at the view.
-/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

/-- The strict screen test (sign `σ`). -/
def PS (σ : ℝ) (u a b : C3) : Prop := 0 < σ * Dc a b u

theorem robust_add_const {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z) (a : ℝ) :
    IsRobustUnimodal (fun i => z i + a) where
  noPeaks B a' b c d hab hbc hcd hdk h := hz.noPeaks B a' b c d hab hbc hcd hdk (by
    simp only [add_lt_add_iff_right] at h; exact h)
  noTriple i j l hij hjl hil e1 e2 := hz.noTriple i j l hij hjl hil
    (add_right_cancel e1) (add_right_cancel e2)
  noLevelRun B a' b c d hab hbc hcd hdk e := by
    have := hz.noLevelRun B a' b c d hab hbc hcd hdk (add_right_cancel e)
    simp only [add_lt_add_iff_right]; exact this

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

lemma fvC_lin (a u : C3) (s δ : ℝ) :
    F.fvC ⟨s * a.x + δ * u.x, s * a.y + δ * u.y, s * a.z + δ * u.z⟩ =
      s • F.fvC a + δ • F.fvC u := by
  simp only [fvC]; module

end Frame7

namespace Shape18
variable (S : Shape18)

/-- The view of `V`, scaled by `1 - s+`: `(t+ (1 - s+), 0, h+ (1 - s+) - k+)` (frame coordinates). -/
def uV : C3 := ⟨-S.sp * S.tp + S.tp, 0, -S.hp * S.sp + S.hp - S.kp⟩

/-- `φ(m1-)` along the view of `V`, in the normalization of `uV`. -/
noncomputable def Vp : ℝ := (1 - S.sp) * (S.hp * S.tm + S.hm * S.tp) - S.kp * S.tm

end Shape18

theorem quadTie_of_nws {z0 z1 z2 z3 : ℝ} (hA : z0 < z1 ∨ z0 < z3 ∨ z2 < z1 ∨ z2 < z3)
    (hB : z1 < z0 ∨ z3 < z0 ∨ z1 < z2 ∨ z3 < z2) : QuadTie z0 z1 z2 z3 := by
  unfold QuadTie
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e1, e2⟩
    rcases hA with h | h | h | h <;> rcases hB with k | k | k | k <;> linarith
  · rintro ⟨e1, e2⟩
    rcases hA with h | h | h | h <;> rcases hB with k | k | k | k <;> linarith
  · rintro ⟨e1, e2⟩
    rcases hA with h | h | h | h <;> rcases hB with k | k | k | k <;> linarith
  · rintro ⟨e1, e2⟩
    rcases hA with h | h | h | h <;> rcases hB with k | k | k | k <;> linarith
  all_goals
    rintro ⟨e1, e2, e3⟩
    rcases hA with h | h | h | h <;> rcases hB with k | k | k | k <;> linarith

theorem robust_quad_of_nws {z0 z1 z2 z3 : ℝ} (hA : z0 < z1 ∨ z0 < z3 ∨ z2 < z1 ∨ z2 < z3)
    (hB : z1 < z0 ∨ z3 < z0 ∨ z1 < z2 ∨ z3 < z2) : IsRobustUnimodal (quad z0 z1 z2 z3) := by
  refine isRobustUnimodal_quad (quadTie_of_nws hA hB) ?_ ?_
  · intro h
    simp only [max_lt_iff, lt_min_iff] at h
    rcases hA with k | k | k | k <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · intro h
    simp only [max_lt_iff, lt_min_iff] at h
    rcases hB with k | k | k | k <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

namespace Shape18
variable (S : Shape18)

/-- The sign of the border `D2` between the rims of `V` (`D2 = tp tm (1-sp)(1-sm) (A1 - μ+ - μ-)`,
cleared of denominators). -/
noncomputable def D2p : ℝ :=
  (1 - S.sm) * (1 - S.sp) * (S.hm * S.tp + S.hp * S.tm) - S.km * S.tp * (1 - S.sp) -
    S.kp * S.tm * (1 - S.sm)

end Shape18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

lemma ptC_0 : F.toFrame7.ptC 0 = ⟨F.S.tp, 0, F.S.hp⟩ := by simp [toFrame7, pt]
lemma ptC_1 : F.toFrame7.ptC 1 = ⟨0, F.S.sp, F.S.kp⟩ := by simp [toFrame7, pt]
lemma ptC_2 : F.toFrame7.ptC 2 = ⟨0, F.S.sm, -F.S.km⟩ := by simp [toFrame7, pt]
lemma ptC_3 : F.toFrame7.ptC 3 = ⟨1, 0, 0⟩ := by simp [toFrame7, pt]
lemma ptC_4 : F.toFrame7.ptC 4 = ⟨0, 1, 0⟩ := by simp [toFrame7, pt]
lemma ptC_5 : F.toFrame7.ptC 5 = ⟨0, 0, 0⟩ := by simp [toFrame7, pt]
lemma ptC_6 : F.toFrame7.ptC 6 = ⟨F.S.tm, 0, -F.S.hm⟩ := by simp [toFrame7, pt]

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

/-- The depth of the point `j` along the view of `T_A` (`m1+ - xa`). -/
noncomputable def dA (j : Fin 7) : ℝ := F.toFrame7.GG (F.toFrame7.ptC j) ⟨F.S.tp - 1, 0, F.S.hp⟩

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

end Minimality.CaseC18

end
