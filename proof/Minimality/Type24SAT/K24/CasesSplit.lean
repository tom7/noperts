module

public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.Type24SAT.K24.KDecs

@[expose] public section

/-!
# Type 24, off `OB1`: the single core ONES, its statement, class unit and class clauses

`Core24One` is the statement of the one SAT core: in the orientation `[0126] < 0`, with `[1234] ≥ 0` (along edge `12`, vertex
`4` is not beyond `3`), some face angle at `1` acute (`¬ OB1`) and off the parallel stratum `ParStr`, the solid is Rupert.

The quad facet `D = {0, 3, 4, 5}` (cyclic order `0 4 3 5`) has the opposite side pairs `x0 - x4`, `x3 - x5` and `x0 - x5`,
`x3 - x4`.  The atoms `KD0435 = kv 3 3 16` and `KD0534 = kv 3 4 15` are `det3 (x0 - x4) (x3 - x5) (N_D)` and
`det3 (x0 - x5) (x3 - x4) (N_D)`, `N_D = F.N 3` the normal of `D`; both vanish exactly when `D` is a parallelogram (`ParD`).
`ParStr` is the hypothesis of `Par.isRupert_par`: `ParD`, and `E ∥ G` (`E:23 = 0`) or `C ∥ I` (`C:36 = 0`).  Its negation is
the pair of clauses `clauseStrE`, `clauseStrC`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

/-- `D` (facet `0345`) is a parallelogram. -/
def Minimality.T24.ParD (x : Fin 7 → ℝ³) (F : S0xFac 9 Minimality.T24.SAT.s0x_S24 x) : Prop :=
  det3 (x 0 - x 4) (x 3 - x 5) (F.N 3) = 0 ∧ det3 (x 0 - x 5) (x 3 - x 4) (F.N 3) = 0

namespace Minimality.H24K.SAT
open Minimality.H29.SAT Minimality.H24.SAT Minimality.H24T.SAT
open Minimality.T24.SAT (s0x_S24)
open Minimality.T24 (ParD)

variable {x : Fin 7 → ℝ³}

open V W in
/-- Some `KD` atom is nonzero: `KD0435+ KD0435- KD0534+ KD0534-`. -/
def clauseNotP : List LitW :=
  [(true, base (kv 3 3 16)), (true, base (ng (kv 3 3 16))), (true, base (kv 3 4 15)), (true, base (ng (kv 3 4 15)))]

/-- The parallel stratum closed by `Par.isRupert_par`: `D` a parallelogram, and `E:23 = 0` or `C:36 = 0`. -/
def ParStr (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ParD x F ∧ (⟪F.N 4, x 2 - x 3⟫ = 0 ∨ ⟪F.N 2, x 3 - x 6⟫ = 0)

/-- **The statement of the single core**: `[0126] < 0`, `[1234] ≥ 0`, some face angle at `1` acute, off the parallel
stratum: Rupert.  Proved as `core24One` (`LinkONES`). -/
def Core24One : Prop :=
  ∀ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x), det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0 →
    0 ≤ det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 1) → ¬ OB1 x → ¬ ParStr x F → IsRupert (univ.image x)

open V W in
/-- The unit: `[1234]` is not negative. -/
def unitsOne : List LitW := [(false, base (ng (br 1 2 3 4)))]

open V W in
/-- `D` is not a parallelogram, or `E:23 ≠ 0`. -/
def clauseStrE : List LitW := clauseNotP ++ [(true, base (fv 4 2 3)), (true, base (ng (fv 4 2 3)))]

open V W in
/-- `D` is not a parallelogram, or `C:36 ≠ 0`. -/
def clauseStrC : List LitW := clauseNotP ++ [(true, base (fv 2 3 6)), (true, base (ng (fv 2 3 6)))]

/-- The class clauses of the single core. -/
def clausesOne : List (List LitW) := [clauseStrE, clauseStrC, clauseOB1]

/-- A nonzero atom makes one of its two sign literals true. -/
private theorem holds_pm (g : H24.SAT.Geo) (v : V) (h : g.atom v ≠ 0) (hv : H24.SAT.rho g v = decide (0 < g.atom v)) :
    evalL (H24.SAT.rho g) (true, v) = true ∨ evalL (H24.SAT.rho g) (true, V.ng v) = true := by
  rcases lt_or_gt_of_ne h with h | h
  · right; simp [evalL, H24.SAT.rho, h]
  · left; simp [evalL, hv, h]

private theorem atom_KD1 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.kv 3 3 16) = det3 (x 0 - x 4) (x 3 - x 5) (F.N 3) := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [H24.SAT.Geo.atom, H24.SAT.Geo.dv, H24.SAT.EA, H24.SAT.EB, H24.SAT.edges, e0, e3, e4, e5, n3]

private theorem atom_KD2 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.kv 3 4 15) = det3 (x 0 - x 5) (x 3 - x 4) (F.N 3) := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [H24.SAT.Geo.atom, H24.SAT.Geo.dv, H24.SAT.EA, H24.SAT.EB, H24.SAT.edges, e0, e3, e4, e5, n3]

private theorem atom_fv423 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.fv 4 2 3) = ⟪F.N 4, x 2 - x 3⟫ := by
  have ep : (geoF F).x 2 = x 2 := geoF_x F 2
  have eq : (geoF F).x 3 = x 3 := geoF_x F 3
  have n : (geoF F).N 4 = F.N 4 := geoF_N F 4
  simp [H24.SAT.Geo.atom, ep, eq, n]

private theorem atom_fv236 (F : S0xFac 9 s0x_S24 x) :
    (geoF F).atom (V.fv 2 3 6) = ⟪F.N 2, x 3 - x 6⟫ := by
  have ep : (geoF F).x 3 = x 3 := geoF_x F 3
  have eq : (geoF F).x 6 = x 6 := geoF_x F 6
  have n : (geoF F).N 2 = F.N 2 := geoF_N F 2
  simp [H24.SAT.Geo.atom, ep, eq, n]

/-- `clauseNotP` holds when `D` is not a parallelogram. -/
private theorem clauseNotP_true (F : S0xFac 9 s0x_S24 x) (hP : ¬ ParD x F) : HoldsW (rhoW (geoF F)) clauseNotP := by
  have : (geoF F).atom (V.kv 3 3 16) ≠ 0 ∨ (geoF F).atom (V.kv 3 4 15) ≠ 0 := by
    rw [atom_KD1, atom_KD2]; by_contra hc; push Not at hc; exact hP hc
  rcases this with h | h
  · rcases holds_pm (geoF F) _ h (by simp [H24.SAT.rho]) with h' | h'
    · exact ⟨_, List.mem_cons_self .., h'⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h'⟩
  · rcases holds_pm (geoF F) _ h (by simp [H24.SAT.rho]) with h' | h'
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h'⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), h'⟩

/-- The unit holds when `[1234] ≥ 0`. -/
theorem unitsOne_true (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 1)) :
    ∀ l ∈ unitsOne, evalW (rhoW (geoF F)) l = true := by
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  intro l hl
  simp only [unitsOne, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  have h0' := not_lt.2 h0
  show evalL (rho (geoF F)) (false, V.ng (V.br 1 2 3 4)) = true
  simp [evalL, H24.SAT.rho, H24.SAT.Geo.atom, e1, e2, e3, e4, h0']

/-- `clauseNotP` with two more literals of an atom `v`. -/
private theorem holds_str (F : S0xFac 9 s0x_S24 x) (v : V)
    (hv : H24.SAT.rho (geoF F) v = decide (0 < (geoF F).atom v))
    (h : ParD x F → (geoF F).atom v ≠ 0) :
    HoldsW (rhoW (geoF F)) (clauseNotP ++ [(true, W.base v), (true, W.base (V.ng v))]) := by
  by_cases hD : ParD x F
  · rcases holds_pm (geoF F) v (h hD) hv with h' | h'
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), h'⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h'⟩
  · obtain ⟨l, hl, hh⟩ := clauseNotP_true F hD
    exact ⟨l, List.mem_append_left _ hl, hh⟩

/-- The class clauses hold off `OB1` and off `ParStr`. -/
theorem clausesOne_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) (hS : ¬ ParStr x F) :
    ∀ C ∈ clausesOne, HoldsW (rhoW (geoF F)) C := by
  intro C hC
  simp only [clausesOne, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · refine holds_str F (V.fv 4 2 3) (by simp [H24.SAT.rho]) fun hD => ?_
    rw [atom_fv423]; exact fun h => hS ⟨hD, Or.inl h⟩
  · refine holds_str F (V.fv 2 3 6) (by simp [H24.SAT.rho]) fun hD => ?_
    rw [atom_fv236]; exact fun h => hS ⟨hD, Or.inr h⟩
  · exact clauseOB1_true F hO

end Minimality.H24K.SAT
