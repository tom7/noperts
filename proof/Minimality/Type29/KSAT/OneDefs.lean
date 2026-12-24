module

public import Minimality.Type29.KSAT.K1Corner
public import Minimality.Type29.KSAT.K1CornerOB
public import Minimality.Type29.KSAT.NfK2
public import Minimality.Type29.KSAT.NfZB

@[expose] public section

/-!
# Type 29: the statement of the single SAT core, and the bridge from its rows

* `Core29One`: chirality `0 < [0123]`, `[0245] ≤ 0`, off the region of the hand proof (class K1a on `OB6` off `Z`) and off
  the region of the Slide leaf: an inward motion.
* `core29One_of_unsat`: unsatisfiable rows that pass the row check `rowSK unitsOne clausesOne` prove `Core29One`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H16T.SAT Minimality.H29K1

/-- The region of the hand proof in the orientation of the core: class K1a on `OB6` off `Z`. -/
def K1aOBr (x : Fin 7 → ℝ³) : Prop :=
  0 < det3 (x 1 - x 0) (x 3 - x 0) (x 4 - x 0) ∧ det3 (x 2 - x 0) (x 4 - x 0) (x 5 - x 0) < 0 ∧
    det3 (x 2 - x 1) (x 3 - x 1) (x 5 - x 1) < 0 ∧ OB6 x ∧ ¬ CornerZ x

/-- The region of the Slide leaf: on `Z1`, the edge `14` orthogonal to the facet `015`, no overhang at one end of `15`. -/
def SlideStr (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S29 x) : Prop := ¬ K2NZ F ∧ CaseB x ∧ ¬ CaseBRes x

/-- **The single core**: chirality `0 < [0123]`, `[0245] ≤ 0` (`V ≤ 0`), off the two hand regions: an inward motion. -/
def Core29One : Prop :=
  ∀ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x), 0 < det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) →
    det3 (x 2 - x 0) (x 4 - x 0) (x 5 - x 0) ≤ 0 → ¬ K1aOBr x → ¬ SlideStr x F → HasInwardMotion (univ.image x)

/-! ### From the core's rows to `Core29One` -/

open V W in
/-- The unit: `[0245]` is not positive. -/
def unitsOne : List LitW := [(false, base (br 0 2 4 5))]

open V W in
/-- Not class K1a: `[0134] ≤ 0` or `[0245] ≥ 0` or `[1235] ≥ 0`. -/
def notK1a : List LitW :=
  [(false, base (br 0 1 3 4)), (false, base (ng (br 0 2 4 5))), (false, base (ng (br 1 2 3 5)))]

open V W in
/-- Off K1a, or an angle at `6` is acute, or the named angle is not obtuse (`17 = 36`, `19 = 46`, `20 = 56`). -/
def clausesRg : List (List LitW) :=
  [notK1a ++ [(true, base (tp 17 20)), (true, base (tp 19 20)), (false, base (tq 17 19))],
   notK1a ++ [(true, base (tp 17 19)), (true, base (tp 19 20)), (false, base (tq 17 20))],
   notK1a ++ [(true, base (tp 17 19)), (true, base (tp 17 20)), (false, base (tq 19 20))]]

open V W in
/-- Off `Z`: some angle at `6` is not right. -/
def offZ : List LitW :=
  [(true, base (tp 17 19)), (true, base (tq 17 19)), (true, base (tp 17 20)), (true, base (tq 17 20)),
   (true, base (tp 19 20)), (true, base (tq 19 20))]

open V W in
/-- Off `Z1`, or the edge `14` is not orthogonal to the facet `015`. -/
def offB : List LitW :=
  [(true, base (kv 5 8 20)), (true, base (ng (kv 5 8 20))), (true, base (kv 5 9 19)), (true, base (ng (kv 5 9 19))),
   (true, base (fv 1 3 4)), (true, base (ng (fv 1 3 4))), (true, base (tp 0 8)), (true, base (tq 0 8)),
   (true, base (tp 4 8)), (true, base (tq 4 8))]

open V W in
/-- The clauses of the Slide leaf: some deep vertex overhangs the edge `15` at `1`, and some at `5`. -/
def clausesSlide : List (List LitW) :=
  [[(false, base (tq 0 9)), (false, base (tp 6 9)), (false, base (tp 7 9))],
   [(false, base (tp 4 9)), (false, base (tp 9 13)), (false, base (tp 9 16))]]

/-- The class clauses of the single core: the region, the Corner Slide clauses on `Z`, the Slide clauses. -/
def clausesOne : List (List LitW) :=
  clausesRg ++ clausesK1.map (offZ ++ ·) ++ clausesSlide.map (offB ++ ·)

variable {x : Fin 7 → ℝ³}

/-- A nonzero atom makes one of its two literals true. -/
private theorem pm_true (g : Geo) (v : V) (hv : rho g v = decide (0 < g.atom v)) (h : g.atom v ≠ 0) :
    evalW (rhoW g) (true, W.base v) = true ∨ evalW (rhoW g) (true, W.base (V.ng v)) = true := by
  rcases lt_or_gt_of_ne h with h | h
  · right; show evalL (rho g) (true, V.ng v) = true; simp [evalL, rho, h]
  · left; show evalL (rho g) (true, v) = true; simp [evalL, hv, h]

private theorem tpq_true (g : Geo) (e f : Nat) (h : ⟪g.vv e, g.vv f⟫ ≠ 0) :
    evalW (rhoW g) (true, W.base (V.tp e f)) = true ∨ evalW (rhoW g) (true, W.base (V.tq e f)) = true := by
  rcases lt_or_gt_of_ne h with h | h
  · right; simp [evalW, rhoW_base, rho, h]
  · left; simp [evalW, rhoW_base, rho, h]

private theorem unitsOne_true (F : S0xFac 9 s0x_S29 x) (h : det3 (x 2 - x 0) (x 4 - x 0) (x 5 - x 0) ≤ 0) :
    ∀ l ∈ unitsOne, evalW (rhoW (geoF F)) l = true := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  intro l hl
  simp only [unitsOne, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  show evalL (rho (geoF F)) (false, V.br 0 2 4 5) = true
  simp [evalL, rho, Geo.atom, e0, e2, e4, e5, not_lt.2 h]

private theorem clausesRg_true (F : S0xFac 9 s0x_S29 x) (h : ¬ K1aOBr x) :
    ∀ C ∈ clausesRg, HoldsW (rhoW (geoF F)) C := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have v17 : (geoF F).vv 17 = x 3 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e3, e6]
  have v19 : (geoF F).vv 19 = x 4 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e4, e6]
  have v20 : (geoF F).vv 20 = x 5 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e5, e6]
  by_cases h0 : 0 < det3 (x 1 - x 0) (x 3 - x 0) (x 4 - x 0)
  swap
  · have : evalW (rhoW (geoF F)) (false, W.base (V.br 0 1 3 4)) = true := by
      show evalL (rho (geoF F)) (false, V.br 0 1 3 4) = true
      simp [evalL, rho, Geo.atom, e0, e1, e3, e4, h0]
    intro C hC
    simp only [clausesRg, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> exact ⟨_, by simp [notK1a], this⟩
  by_cases h1 : det3 (x 2 - x 0) (x 4 - x 0) (x 5 - x 0) < 0
  swap
  · have : evalW (rhoW (geoF F)) (false, W.base (V.ng (V.br 0 2 4 5))) = true := by
      show evalL (rho (geoF F)) (false, V.ng (V.br 0 2 4 5)) = true
      simp [evalL, rho, Geo.atom, e0, e2, e4, e5, h1]
    intro C hC
    simp only [clausesRg, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      exact ⟨(false, W.base (V.ng (V.br 0 2 4 5))), by simp [notK1a], this⟩
  by_cases h2 : det3 (x 2 - x 1) (x 3 - x 1) (x 5 - x 1) < 0
  swap
  · have : evalW (rhoW (geoF F)) (false, W.base (V.ng (V.br 1 2 3 5))) = true := by
      show evalL (rho (geoF F)) (false, V.ng (V.br 1 2 3 5)) = true
      simp [evalL, rho, Geo.atom, e1, e2, e3, e5, h2]
    intro C hC
    simp only [clausesRg, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      exact ⟨(false, W.base (V.ng (V.br 1 2 3 5))), by simp [notK1a], this⟩
  have p1 : 0 < ⟪x 3 - x 6, x 4 - x 6⟫ → evalW (rhoW (geoF F)) (true, W.base (V.tp 17 19)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v17, v19, h]
  have p2 : 0 < ⟪x 3 - x 6, x 5 - x 6⟫ → evalW (rhoW (geoF F)) (true, W.base (V.tp 17 20)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v17, v20, h]
  have p3 : 0 < ⟪x 4 - x 6, x 5 - x 6⟫ → evalW (rhoW (geoF F)) (true, W.base (V.tp 19 20)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v19, v20, h]
  have q1 : 0 ≤ ⟪x 3 - x 6, x 4 - x 6⟫ → evalW (rhoW (geoF F)) (false, W.base (V.tq 17 19)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v17, v19, not_lt.2 h]
  have q2 : 0 ≤ ⟪x 3 - x 6, x 5 - x 6⟫ → evalW (rhoW (geoF F)) (false, W.base (V.tq 17 20)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v17, v20, not_lt.2 h]
  have q3 : 0 ≤ ⟪x 4 - x 6, x 5 - x 6⟫ → evalW (rhoW (geoF F)) (false, W.base (V.tq 19 20)) = true := fun h => by
    simp [evalW, rhoW_base, rho, v19, v20, not_lt.2 h]
  have hc : (0 < ⟪x 3 - x 6, x 4 - x 6⟫ ∨ 0 < ⟪x 3 - x 6, x 5 - x 6⟫ ∨ 0 < ⟪x 4 - x 6, x 5 - x 6⟫) ∨ CornerZ x := by
    by_contra hn
    rw [not_or] at hn
    refine h ⟨h0, h1, h2, ?_, hn.2⟩
    have := hn.1
    simp only [not_or, not_lt] at this
    exact this
  intro C hC
  simp only [clausesRg, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hc with (a | a | a) | ⟨z1, z2, z3⟩
  · rcases hC with rfl | rfl | rfl
    · exact ⟨_, by simp [notK1a], q1 a.le⟩
    · exact ⟨_, by simp [notK1a], p1 a⟩
    · exact ⟨_, by simp [notK1a], p1 a⟩
  · rcases hC with rfl | rfl | rfl
    · exact ⟨_, by simp [notK1a], p2 a⟩
    · exact ⟨_, by simp [notK1a], q2 a.le⟩
    · exact ⟨_, by simp [notK1a], p2 a⟩
  · rcases hC with rfl | rfl | rfl
    · exact ⟨_, by simp [notK1a], p3 a⟩
    · exact ⟨_, by simp [notK1a], p3 a⟩
    · exact ⟨_, by simp [notK1a], q3 a.le⟩
  · rcases hC with rfl | rfl | rfl
    · exact ⟨_, by simp [notK1a], q1 z1.ge⟩
    · exact ⟨_, by simp [notK1a], q2 z2.ge⟩
    · exact ⟨_, by simp [notK1a], q3 z3.ge⟩

private theorem offZ_true (F : S0xFac 9 s0x_S29 x) (h : ¬ CornerZ x) : HoldsW (rhoW (geoF F)) offZ := by
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have v17 : (geoF F).vv 17 = x 3 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e3, e6]
  have v19 : (geoF F).vv 19 = x 4 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e4, e6]
  have v20 : (geoF F).vv 20 = x 5 - x 6 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e5, e6]
  unfold CornerZ at h
  simp only [not_and_or] at h
  rcases h with h | h | h
  · rcases tpq_true (geoF F) 17 19 (by rwa [v17, v19]) with t | t <;> exact ⟨_, by simp [offZ], t⟩
  · rcases tpq_true (geoF F) 17 20 (by rwa [v17, v20]) with t | t <;> exact ⟨_, by simp [offZ], t⟩
  · rcases tpq_true (geoF F) 19 20 (by rwa [v19, v20]) with t | t <;> exact ⟨_, by simp [offZ], t⟩

private theorem offB_true (F : S0xFac 9 s0x_S29 x) (h : ¬ (¬ K2NZ F ∧ CaseB x)) : HoldsW (rhoW (geoF F)) offB := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have n5 : (geoF F).N 5 = F.N 5 := geoF_N F 5
  have n1 : (geoF F).N 1 = F.N 1 := geoF_N F 1
  have d8 : (geoF F).dv 8 = x 1 - x 4 := by simp [Geo.dv, EA, EB, edges, e1, e4]
  have d20 : (geoF F).dv 20 = x 5 - x 6 := by simp [Geo.dv, EA, EB, edges, e5, e6]
  have d9 : (geoF F).dv 9 = x 1 - x 5 := by simp [Geo.dv, EA, EB, edges, e1, e5]
  have d19 : (geoF F).dv 19 = x 4 - x 6 := by simp [Geo.dv, EA, EB, edges, e4, e6]
  have v0 : (geoF F).vv 0 = x 0 - x 1 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e1]
  have v4 : (geoF F).vv 4 = x 0 - x 5 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e5]
  have v8 : (geoF F).vv 8 = x 1 - x 4 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e4]
  have a1 : (geoF F).atom (V.kv 5 8 20) = det3 (x 1 - x 4) (x 5 - x 6) (F.N 5) := by simp [Geo.atom, d8, d20, n5]
  have a2 : (geoF F).atom (V.kv 5 9 19) = det3 (x 1 - x 5) (x 4 - x 6) (F.N 5) := by simp [Geo.atom, d9, d19, n5]
  have a3 : (geoF F).atom (V.fv 1 3 4) = ⟪F.N 1, x 3 - x 4⟫ := by simp [Geo.atom, e3, e4, n1]
  unfold K2NZ CaseB at h
  rw [not_not, not_and_or, not_and_or, not_and_or, not_and_or] at h
  rcases h with (h | h | h) | h | h
  · rcases pm_true (geoF F) (V.kv 5 8 20) (by simp [rho]) (by rwa [a1]) with t | t <;> exact ⟨_, by simp [offB], t⟩
  · rcases pm_true (geoF F) (V.kv 5 9 19) (by simp [rho]) (by rwa [a2]) with t | t <;> exact ⟨_, by simp [offB], t⟩
  · rcases pm_true (geoF F) (V.fv 1 3 4) (by simp [rho]) (by rwa [a3]) with t | t <;> exact ⟨_, by simp [offB], t⟩
  · rcases tpq_true (geoF F) 0 8 (by rwa [v0, v8, real_inner_comm]) with t | t <;> exact ⟨_, by simp [offB], t⟩
  · rcases tpq_true (geoF F) 4 8 (by rwa [v4, v8, real_inner_comm]) with t | t <;> exact ⟨_, by simp [offB], t⟩

/-- The two clauses of the Slide leaf hold under the residue hypothesis `CaseBRes` (overhang at both ends of `15`). -/
private theorem clausesSlide_true (F : S0xFac 9 s0x_S29 x) (h : CaseBRes x) :
    ∀ C ∈ clausesSlide, HoldsW (rhoW (geoF F)) C := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have v0 : (geoF F).vv 0 = x 0 - x 1 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e1]
  have v4 : (geoF F).vv 4 = x 0 - x 5 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e5]
  have v6 : (geoF F).vv 6 = x 1 - x 2 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e2]
  have v7 : (geoF F).vv 7 = x 1 - x 3 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e3]
  have v9 : (geoF F).vv 9 = x 1 - x 5 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e1, e5]
  have v13 : (geoF F).vv 13 = x 2 - x 5 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e2, e5]
  have v16 : (geoF F).vv 16 = x 3 - x 5 := by simp [Geo.vv, Geo.dv, EA, EB, edges, e3, e5]
  have neg2 : ∀ a b c d : ℝ³, ⟪a - b, c - d⟫ = ⟪b - a, d - c⟫ := by
    intro a b c d
    rw [← neg_sub b a, ← neg_sub d c, inner_neg_left, inner_neg_right, neg_neg]
  obtain ⟨⟨p, hp, hP⟩, ⟨q, hq, hQ⟩⟩ := h
  intro C hC
  simp only [clausesSlide, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(false, W.base (V.tq 0 9)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tq 0 9) = true
      have : ⟪x 0 - x 1, x 1 - x 5⟫ = -⟪x 0 - x 1, x 5 - x 1⟫ := by
        rw [← neg_sub (x 5) (x 1), inner_neg_right]
      have : ¬ ⟪x 0 - x 1, x 1 - x 5⟫ < 0 := by linarith
      simpa [evalL, rho, v0, v9] using this
    · refine ⟨(false, W.base (V.tp 6 9)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tp 6 9) = true
      have : ¬ 0 < ⟪x 1 - x 2, x 1 - x 5⟫ := by rw [neg2]; linarith
      simpa [evalL, rho, v6, v9] using this
    · refine ⟨(false, W.base (V.tp 7 9)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tp 7 9) = true
      have : ¬ 0 < ⟪x 1 - x 3, x 1 - x 5⟫ := by rw [neg2]; linarith
      simpa [evalL, rho, v7, v9] using this
  · simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨(false, W.base (V.tp 4 9)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tp 4 9) = true
      have : ¬ 0 < ⟪x 0 - x 5, x 1 - x 5⟫ := by linarith
      simpa [evalL, rho, v4, v9] using this
    · refine ⟨(false, W.base (V.tp 9 13)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tp 9 13) = true
      have : ¬ 0 < ⟪x 1 - x 5, x 2 - x 5⟫ := by rw [real_inner_comm]; linarith
      simpa [evalL, rho, v9, v13] using this
    · refine ⟨(false, W.base (V.tp 9 16)), by simp, ?_⟩
      show evalL (rho (geoF F)) (false, V.tp 9 16) = true
      have : ¬ 0 < ⟪x 1 - x 5, x 3 - x 5⟫ := by rw [real_inner_comm]; linarith
      simpa [evalL, rho, v9, v16] using this

private theorem clausesOne_true (F : S0xFac 9 s0x_S29 x) (hNR : ¬ HasInwardMotion (univ.image x)) (hK : ¬ K1aOBr x)
    (hS : ¬ SlideStr x F) : ∀ C ∈ clausesOne, HoldsW (rhoW (geoF F)) C := by
  intro C hC
  simp only [clausesOne, List.mem_append, List.mem_map] at hC
  rcases hC with (hC | ⟨C', hC', rfl⟩) | ⟨C', hC', rfl⟩
  · exact clausesRg_true F hK C hC
  · by_cases hZ : CornerZ x
    · obtain ⟨l, hl, hh⟩ := clausesK1_true F hZ hNR C' hC'
      exact ⟨l, List.mem_append_right _ hl, hh⟩
    · obtain ⟨l, hl, hh⟩ := offZ_true F hZ
      exact ⟨l, List.mem_append_left _ hl, hh⟩
  · by_cases hB : ¬ K2NZ F ∧ CaseB x
    · have hR : CaseBRes x := by by_contra hR; exact hS ⟨hB.1, hB.2, hR⟩
      obtain ⟨l, hl, hh⟩ := clausesSlide_true F hR C' hC'
      exact ⟨l, List.mem_append_right _ hl, hh⟩
    · obtain ⟨l, hl, hh⟩ := offB_true F hB
      exact ⟨l, List.mem_append_left _ hl, hh⟩

/-- **The row bridge**: an unsatisfiable set of rows that all pass the row check `rowSK unitsOne clausesOne` proves `Core29One`. -/
theorem core29One_of_unsat (chunks : List (List W)) (rows : List (List Nat)) (hA : CoreUnsat rows)
    (hall : ∀ ch ∈ rows, ∀ n ∈ ch, rowSK unitsOne clausesOne chunks n = true) : Core29One := by
  intro x F hc h0 hK hS
  by_contra hNR
  exact hNR (caseSK_of_unsat chunks rows unitsOne clausesOne hA hall F (geoOK_of F hc) (unitsOne_true F h0)
    (clausesOne_true F hNR hK hS))

end Minimality.H29K.SAT
