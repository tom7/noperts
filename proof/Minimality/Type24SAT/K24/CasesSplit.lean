module

public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.SignSAT.ClassDec
public import Minimality.Type24SAT.Top
public import MathlibSubset

@[expose] public section

/-!
# Type 24, off `OB1`: the single core ONES, its statement, class unit and class clauses

`Core24One` is the statement of the one SAT core: in the orientation `[0126] < 0`, with `[1234] ≥ 0` (along edge `12`, vertex
`4` is not beyond `3`), some face angle at `1` acute (`¬ OB1`) and off the parallel stratum `ParStr`, the solid is Rupert.

The quad facet `D = {0, 3, 4, 5}` (cyclic order `0 4 3 5`) has the opposite side pairs `x0 - x4`, `x3 - x5` and `x0 - x5`,
`x3 - x4`.  The atoms `KD0435 = kv 3 3 16` and `KD0534 = kv 3 4 15` are `det3 (x0 - x4) (x3 - x5) (N_D)` and
`det3 (x0 - x5) (x3 - x4) (N_D)`, `N_D = F.N 3` the normal of `D`; both vanish exactly when `D` is a parallelogram (`ParD`).
`ParStr` is the hypothesis of `Par.hasInwardMotion_par`: `ParD`, and `E ∥ G` (`E:23 = 0`) or `C ∥ I` (`C:36 = 0`).  Its negation is
the pair of clauses `clauseStrE`, `clauseStrC`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

/-- `D` (facet `0345`) is a parallelogram. -/
def Minimality.T24.ParD (x : Fin 7 → ℝ³) (F : S0xFac 9 Minimality.T24.SAT.s0x_S24 x) : Prop :=
  det3 (x 0 - x 4) (x 3 - x 5) (F.N 3) = 0 ∧ det3 (x 0 - x 5) (x 3 - x 4) (F.N 3) = 0

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H29.SAT Minimality.H24.SAT Minimality.H16T.SAT
open Minimality.T24.SAT (s0x_S24)
open Minimality.T24 (ParD)

variable {x : Fin 7 → ℝ³}

open V W in
/-- The OB1 clause: some face angle at vertex `1` is acute (`0 = d01`, `6 = d12`, `10 = d16`). -/
def clauseOB1 : List LitW :=
  [(true, base (tq 0 6)), (true, base (tq 0 10)), (true, base (tp 6 10))]

/-- The OB1 clause holds when one face angle at vertex `1` is acute. -/
theorem clauseOB1_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) : HoldsW (rhoW (geoF F)) clauseOB1 := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have v0 : (geoF F).vv 0 = x 0 - x 1 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e1]
  have v6 : (geoF F).vv 6 = x 1 - x 2 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e2]
  have v10 : (geoF F).vv 10 = x 1 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e6]
  unfold OB1 at hO
  simp only [not_and_or, not_le] at hO
  have n6 : x 1 - x 2 = -(x 2 - x 1) := by abel
  have n10 : x 1 - x 6 = -(x 6 - x 1) := by abel
  rcases hO with h | h | h
  · have h' : ⟪x 0 - x 1, x 1 - x 2⟫ < 0 := by rw [n6, inner_neg_right]; linarith
    exact ⟨_, List.mem_cons_self .., by simp [evalW, rhoW_base, rho, v0, v6, h']⟩
  · have h' : ⟪x 0 - x 1, x 1 - x 6⟫ < 0 := by rw [n10, inner_neg_right]; linarith
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by
      simp [evalW, rhoW_base, rho, v0, v10, h']⟩
  · have h' : 0 < ⟪x 1 - x 2, x 1 - x 6⟫ := by rw [n6, n10, inner_neg_left, inner_neg_right]; linarith
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by
      simp [evalW, rhoW_base, rho, v6, v10, h']⟩

open V W in
/-- Some `KD` atom is nonzero: `KD0435+ KD0435- KD0534+ KD0534-`. -/
def clauseNotP : List LitW :=
  [(true, base (kv 3 3 16)), (true, base (ng (kv 3 3 16))), (true, base (kv 3 4 15)), (true, base (ng (kv 3 4 15)))]

/-- The parallel stratum closed by `Par.hasInwardMotion_par`: `D` a parallelogram, and `E:23 = 0` or `C:36 = 0`. -/
def ParStr (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ParD x F ∧ (⟪F.N 4, x 2 - x 3⟫ = 0 ∨ ⟪F.N 2, x 3 - x 6⟫ = 0)

open V W in
/-- `D` is not a parallelogram, or `E:23 ≠ 0`. -/
def clauseStrE : List LitW := clauseNotP ++ [(true, base (fv 4 2 3)), (true, base (ng (fv 4 2 3)))]

open V W in
/-- `D` is not a parallelogram, or `C:36 ≠ 0`. -/
def clauseStrC : List LitW := clauseNotP ++ [(true, base (fv 2 3 6)), (true, base (ng (fv 2 3 6)))]

/-- The class clauses of the single core. -/
def clausesOne : List (List LitW) := [clauseStrE, clauseStrC, clauseOB1]

private theorem atom_KD1 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.kv 3 3 16) = det3 (x 0 - x 4) (x 3 - x 5) (F.N 3) := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [Geo.atom, Geo.dv, EA, EB, edges, e0, e3, e4, e5, n3]

private theorem atom_KD2 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.kv 3 4 15) = det3 (x 0 - x 5) (x 3 - x 4) (F.N 3) := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [Geo.atom, Geo.dv, EA, EB, edges, e0, e3, e4, e5, n3]

private theorem atom_fv423 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.fv 4 2 3) = ⟪F.N 4, x 2 - x 3⟫ := by
  have ep : (geoF F).x 2 = x 2 := geoF_x F 2
  have eq : (geoF F).x 3 = x 3 := geoF_x F 3
  have n : (geoF F).N 4 = F.N 4 := geoF_N F 4
  simp [Geo.atom, ep, eq, n]

private theorem atom_fv236 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.fv 2 3 6) = ⟪F.N 2, x 3 - x 6⟫ := by
  have ep : (geoF F).x 3 = x 3 := geoF_x F 3
  have eq : (geoF F).x 6 = x 6 := geoF_x F 6
  have n : (geoF F).N 2 = F.N 2 := geoF_N F 2
  simp [Geo.atom, ep, eq, n]

/-- `clauseNotP` holds when `D` is not a parallelogram. -/
private theorem clauseNotP_true (F : S0xFac 9 s0x_S24 x) (hP : ¬ ParD x F) : HoldsW (rhoW (geoF F)) clauseNotP := by
  have : (geoF F).atom (V.kv 3 3 16) ≠ 0 ∨ (geoF F).atom (V.kv 3 4 15) ≠ 0 := by
    rw [atom_KD1, atom_KD2]; by_contra hc; push Not at hc; exact hP hc
  rcases this with h | h
  · exact holdsW_atom_ne (a := V.kv 3 3 16) (by simp [rho]) (by simp [clauseNotP]) (by simp [clauseNotP]) h
  · exact holdsW_atom_ne (a := V.kv 3 4 15) (by simp [rho]) (by simp [clauseNotP]) (by simp [clauseNotP]) h

/-- `clauseNotP` with two more literals of an atom `v`. -/
private theorem holds_str (F : S0xFac 9 s0x_S24 x) (v : V)
    (hv : rho (geoF F) v = decide (0 < (geoF F).atom v))
    (h : ParD x F → (geoF F).atom v ≠ 0) :
    HoldsW (rhoW (geoF F)) (clauseNotP ++ [(true, W.base v), (true, W.base (V.ng v))]) := by
  by_cases hD : ParD x F
  · exact holdsW_atom_ne hv (by simp) (by simp) (h hD)
  · obtain ⟨l, hl, hh⟩ := clauseNotP_true F hD
    exact ⟨l, List.mem_append_left _ hl, hh⟩

/-- The class clauses hold off `OB1` and off `ParStr`. -/
theorem clausesOne_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) (hS : ¬ ParStr x F) :
    ∀ C ∈ clausesOne, HoldsW (rhoW (geoF F)) C := by
  intro C hC
  simp only [clausesOne, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · refine holds_str F (V.fv 4 2 3) (by simp [rho]) fun hD => ?_
    rw [atom_fv423]; exact fun h => hS ⟨hD, Or.inl h⟩
  · refine holds_str F (V.fv 2 3 6) (by simp [rho]) fun hD => ?_
    rw [atom_fv236]; exact fun h => hS ⟨hD, Or.inr h⟩
  · exact clauseOB1_true F hO

end Minimality.H24K.SAT
