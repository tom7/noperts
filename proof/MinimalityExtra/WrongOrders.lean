module

public import MinimalityExtra.FiveWrongOrders
public import MinimalityExtra.ThreeBalancedVertices
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# Bipyramids over a pentagon with a wrong order at every balanced vertex

Proof of `BipyramidWithWrongOrdersLocally`.

- `ex1`, `ex3`, `ex5`: Examples with one, three and five balanced vertices.
- `exP`: An example with five balanced vertices and two parallel faces without a common vertex (`exP_parallel`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.WrongOrders

open EdgeViewOfABipyramid (rename)
open PlaneThroughTwoEdges (outer_of)

theorem _root_.MinimalityExtra.bipyramidWithWrongOrdersLocally : BipyramidWithWrongOrdersLocally := by
  intro x U V hU hV y o balanced hw hn
  have n : ∀ k, balanced k → _ := fun k B => And.intro (fun ⟨r, r0, h⟩ => (hn k B r r0).1 h : ¬ CentersOfABipyramid.Lab _ _ _ _ _ _) <|
    And.intro (fun ⟨r, r0, h⟩ => (hn k B r r0).2.1 h : ¬ CentersOfABipyramid.Lab _ _ _ _ _ _) <|
      And.intro (fun ⟨r, r0, h⟩ => (hn k B r r0).2.2.1 h : ¬ CentersOfABipyramid.Lab _ _ _ _ _ _) (fun ⟨r, r0, h⟩ => (hn k B r r0).2.2.2 h : ¬ CentersOfABipyramid.Lab _ _ _ _ _ _)
  by_cases h : ∀ k, balanced k
  · exact FiveWrongOrders.five ⟨⟨hU, hV, fun k => (h k).1, fun k => (h k).2⟩, fun k => (n k (h k)).1, fun k => (n k (h k)).2.1, fun k => (n k (h k)).2.2.1, fun k => (n k (h k)).2.2.2, fun k => hw k (h k)⟩
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ThreeBalancedVertices.unbalanced (ThreeBalancedVertices.faces_of hU hV) hk fun k B => ⟨hw k B, (n k B).1, (n k B).2.1, (n k B).2.2.1, (n k B).2.2.2⟩

/-! ### Examples -/

theorem ex1 (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (OneBalancedVertex.ex i)) := by
  have F := OneBalancedVertex.ex_faces
  have B0 : ∀ k : Fin 5, ThreeBalancedVertices.Balanced OneBalancedVertex.ex k → k = 0 := fun k B => by
    fin_cases k <;> simp [ThreeBalancedVertices.Balanced, OneBalancedVertex.O, OneBalancedVertex.ex, det3] at B ⊢ <;> norm_num at B
  refine bipyramidWithWrongOrdersLocally OneBalancedVertex.ex OneBalancedVertex.exU OneBalancedVertex.exV ?_ ?_ (fun k B => ?_) (fun k B => ?_) L
  · intro i; fin_cases i
    exacts [rename F.a0 id (by decide), rename F.a1 id (by decide), rename F.a2 id (by decide), rename F.a3 id (by decide), rename F.a4 id (by decide)]
  · intro i; fin_cases i
    exacts [rename F.b0 id (by decide), rename F.b1 id (by decide), rename F.b2 id (by decide), rename F.b3 id (by decide), rename F.b4 id (by decide)]
  · obtain rfl := B0 k B
    exact OneBalancedVertex.ex_wrong
  · obtain rfl := B0 k B
    exact OneBalancedVertex.ex_noView

section
open ThreeBalancedVertices

theorem ex3 (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  refine bipyramidWithWrongOrdersLocally ex exU exV exU_normal exV_normal ?_ ?_ L
  · intro k B
    fin_cases k <;> simp [ex, det3] at B <;> norm_num at B <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k B r r0
    fin_cases k <;> simp [ex, det3] at B <;> norm_num at B <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

end

section
open CentersOfABipyramid

theorem ex5 (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  refine bipyramidWithWrongOrdersLocally ex exU exV exU_normal exV_normal ?_ ?_ L
  · intro k _
    fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k _ r r0
    fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

end

/-- A bipyramid with five balanced vertices. The faces `045` and `236` are parallel. -/
noncomputable def exP : Fin 7 → ℝ³ :=
  ![!₂[1, -2, -1], !₂[2, 1, -1], !₂[2, 3, 0], !₂[-2, 3, 4], !₂[-3, -4, -1], !₂[0, 0, 4], !₂[0, 0, -4]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exP, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- The outer normals of `exP` at the apex `5`. -/
noncomputable def exPU : Fin 5 → ℝ³ := ![!₂[3, -1, 1], !₂[11, -2, 4], !₂[3, 2, 3], !₂[-15, -10, 17], !₂[1, -2, 1]]

/-- The outer normals of `exP` at the apex `6`. -/
noncomputable def exPV : Fin 5 → ℝ³ := ![!₂[9, -3, -5], !₂[5, 2, -4], !₂[-1, 2, -1], !₂[-41, 18, -17], !₂[3, -6, -5]]

theorem exP_parallel : exPU 4 = (-1 : ℝ) • exPV 2 := by
  ext i; fin_cases i <;> simp [exPU, exPV]

theorem exPU_normal : ∀ i : Fin 5, IsOuterNormal exP {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exPU i) := by
  have h0 : IsOuterNormal exP {0, 1, 5} !₂[3, -1, 1] := outer_of 4 (by face)
  have h1 : IsOuterNormal exP {1, 2, 5} !₂[11, -2, 4] := outer_of 16 (by face)
  have h2 : IsOuterNormal exP {2, 3, 5} !₂[3, 2, 3] := outer_of 12 (by face)
  have h3 : IsOuterNormal exP {3, 4, 5} !₂[-15, -10, 17] := outer_of 68 (by face)
  have h4 : IsOuterNormal exP {0, 4, 5} !₂[1, -2, 1] := outer_of 4 (by face)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exPV_normal : ∀ i : Fin 5, IsOuterNormal exP {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exPV i) := by
  have h0 : IsOuterNormal exP {0, 1, 6} !₂[9, -3, -5] := outer_of 20 (by face)
  have h1 : IsOuterNormal exP {1, 2, 6} !₂[5, 2, -4] := outer_of 16 (by face)
  have h2 : IsOuterNormal exP {2, 3, 6} !₂[-1, 2, -1] := outer_of 4 (by face)
  have h3 : IsOuterNormal exP {3, 4, 6} !₂[-41, 18, -17] := outer_of 68 (by face)
  have h4 : IsOuterNormal exP {0, 4, 6} !₂[3, -6, -5] := outer_of 20 (by face)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exP_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exP i)) := by
  refine bipyramidWithWrongOrdersLocally exP exPU exPV exPU_normal exPV_normal ?_ ?_ L
  · intro k _
    fin_cases k <;> simp [exP, exPU, exPV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k _ r r0
    fin_cases k <;> simp [exP, exPU, exPV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

/-- All five vertices of `exP` are balanced. -/
theorem exP_balanced : ∀ k, ThreeBalancedVertices.Balanced exP k := by
  intro k; fin_cases k <;> simp [ThreeBalancedVertices.Balanced, OneBalancedVertex.O, exP, det3] <;> norm_num

end MinimalityExtra.WrongOrders
