module

public import Minimality.SignSAT.ClassDec
public import Minimality.Type24SAT.K24.CasesSplit
public import Minimality.Type24SAT.K24.StrS2
public import Minimality.Type24SAT.K24.ParOffOB1

@[expose] public section

/-!
# Type 24, on `OB1`: the clauses that a solid without inward motion satisfies

No face angle at vertex `1` is acute (`OB1`): three clauses with one literal each, `clausesAngle`.  Two strata have a hand proof that needs
no condition at vertex `1`, so their negations are clauses too:
* `clauseStrE`, `clauseStrC` (`CasesSplit`): the parallel stratum (`Par.hasInwardMotion_par`);
* `clauseLevel`: `03` orthogonal to the plane `2456`, `01` orthogonal to `26`, and `1` at most as far from the facet `D = 0345` as `2`
  and `6` (`S2.s2_level`).
The views are the edges `0 = 01`, `2 = 03`, `6 = 12`, `10 = 16`, `13 = 25`, `14 = 26`, `19 = 46`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24K.SAT
open Minimality.H29.SAT Minimality.H24.SAT Minimality.H16T.SAT
open Minimality.T24.SAT (s0x_S24)

variable {x : Fin 7 → ℝ³}

open V W in
/-- No face angle at vertex `1` is acute. -/
def clausesAngle : List (List LitW) := [[(false, base (tq 0 6))], [(false, base (tq 0 10))], [(false, base (tp 6 10))]]

open V W in
/-- `03` orthogonal to the plane `2456`, `01` orthogonal to `26`, `1` at most as far from `D` as `2`: excluded. -/
def clauseLevel : List LitW :=
  [(true, base (tp 2 13)), (true, base (tq 2 13)), (true, base (tp 2 14)), (true, base (tq 2 14)), (true, base (tp 2 19)),
    (true, base (tq 2 19)), (true, base (tp 0 14)), (true, base (tq 0 14)), (true, base (fv 3 2 6)), (true, base (ng (fv 3 2 6))),
    (true, base (ng (fv 3 1 2)))]

/-- The clauses of `OB1`. -/
def clausesObt : List (List LitW) := clausesAngle ++ [clauseStrE, clauseStrC, clauseLevel]

open V W in
/-- The region of the core: `3` is further than `6` from the facet `A = 012`, and `3` is further than `2` from `B = 016`, or `2` isn't
further than `3` from `E = 046`, or `3` isn't further than `6` from `C = 025`. -/
def clausesRegion : List (List LitW) :=
  [[(true, base (ng (fv 0 3 6)))], [(false, base (ng (fv 4 2 3))), (false, base (ng (fv 2 3 6))), (true, base (fv 1 2 3))]]

/-- A sign atom `fv t i j` of the real data. -/
theorem holds_fv_iff (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) :
    HoldsW (rhoW (geoF F)) [(true, W.base (V.fv t i j))] ↔ 0 < ⟪F.N t, x i - x j⟫ := by
  simp [HoldsW, evalW, rhoW_base, rho, Geo.atom, geoF_x F, geoF_N F]

/-- A negated sign atom `fv t i j` of the real data. -/
theorem holds_ng_fv_iff (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) :
    HoldsW (rhoW (geoF F)) [(true, W.base (V.ng (V.fv t i j)))] ↔ ⟪F.N t, x i - x j⟫ < 0 := by
  simp [HoldsW, evalW, rhoW_base, rho, Geo.atom, geoF_x F, geoF_N F]

/-- `clausesAngle` holds on `OB1`. -/
private theorem clausesAngle_true (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ∀ C ∈ clausesAngle, HoldsW (rhoW (geoF F)) C := by
  obtain ⟨h1, h2, h3⟩ := hO
  have v0 := vv_geoF F 0 (by decide) (a := 0) (b := 1) rfl rfl
  have v6 := vv_geoF F 6 (by decide) (a := 1) (b := 2) rfl rfl
  have v10 := vv_geoF F 10 (by decide) (a := 1) (b := 6) rfl rfl
  have n : ∀ i : Fin 7, x 1 - x i = -(x i - x 1) := fun i => by abel
  intro C hC
  simp only [clausesAngle, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · rw [holds_nneg_iff, v0, v6, n 2, inner_neg_right]; exact Or.inl (by linarith)
  · rw [holds_nneg_iff, v0, v10, n 6, inner_neg_right]; exact Or.inl (by linarith)
  · rw [holds_npos_iff, v6, v10, n 2, n 6, inner_neg_neg]; exact Or.inl h3

open W V in
/-- The two parallel clauses: `D` is not a parallelogram, or the atom `fv t i j` is not zero. -/
private theorem clauseStr_true (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i j : Fin 7) (h : T24.ParD x F → ⟪F.N t, x i - x j⟫ ≠ 0) :
    HoldsW (rhoW (geoF F)) (clauseNotP ++ [(true, base (fv t i j)), (true, base (ng (fv t i j)))]) := by
  by_contra hn
  have z : ∀ a : V, rho (geoF F) a = decide (0 < (geoF F).atom a) →
      (true, base a) ∈ clauseNotP ++ [(true, base (fv t i j)), (true, base (ng (fv t i j)))] →
      (true, base (ng a)) ∈ clauseNotP ++ [(true, base (fv t i j)), (true, base (ng (fv t i j)))] → (geoF F).atom a = 0 :=
    fun a ha h1 h2 => by_contra fun hne => hn (holdsW_atom_ne ha h1 h2 hne)
  have z1 := z (kv 3 3 16) (by simp [rho]) (by simp [clauseNotP]) (by simp [clauseNotP])
  have z2 := z (kv 3 4 15) (by simp [rho]) (by simp [clauseNotP]) (by simp [clauseNotP])
  have z3 := z (fv t i j) (by simp [rho]) (by simp) (by simp)
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp only [Geo.atom, geoF_x F, geoF_N F] at z3
  simp [Geo.atom, Geo.dv, EA, EB, edges, e0, e3, e4, e5, n3] at z1 z2
  exact h ⟨z1, z2⟩ z3

/-- `clauseLevel` holds if there is no inward motion. -/
private theorem clauseLevel_true (F : S0xFac 9 s0x_S24 x) (hR : ¬ HasInwardMotion (univ.image x)) :
    HoldsW (rhoW (geoF F)) clauseLevel := by
  rw [clauseLevel, holds_ne_iff, holds_ne_iff, holds_ne_iff, holds_ne_iff, vv_geoF F 0 (by decide) (a := 0) (b := 1) rfl rfl,
    vv_geoF F 2 (by decide) (a := 0) (b := 3) rfl rfl, vv_geoF F 13 (by decide) (a := 2) (b := 5) rfl rfl,
    vv_geoF F 14 (by decide) (a := 2) (b := 6) rfl rfl, vv_geoF F 19 (by decide) (a := 4) (b := 6) rfl rfl]
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨h25, h26, h46, h01, hs⟩ := h
  have e : ∀ {i j k l : Fin 7}, ⟪x i - x j, x k - x l⟫ = 0 → ⟪x j - x i, x l - x k⟫ = 0 := fun {i j k l} h => by
    rw [← neg_sub (x i), ← neg_sub (x k), inner_neg_neg, h]
  have hs' : ⟪F.N 3, x 2 - x 6⟫ = 0 ∧ 0 ≤ ⟪F.N 3, x 1 - x 2⟫ := by
    have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
    have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
    have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
    have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
    simp [HoldsW, evalW, rhoW_base, rho, Geo.atom, e1, e2, e6, n3] at hs
    exact ⟨le_antisymm hs.1 hs.2.1, hs.2.2⟩
  exact hR (S2.s2_level F (e h25) (e h26) (e h46) (by rw [← neg_sub, inner_neg_right, hs'.1, neg_zero]) (e h01) hs'.2)

/-- **The clauses of `OB1` hold** for a solid with `OB1` that has no inward motion. -/
theorem clausesObt_true (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : ¬ HasInwardMotion (univ.image x)) :
    ∀ C ∈ clausesObt, HoldsW (rhoW (geoF F)) C := by
  intro C hC
  rcases List.mem_append.1 hC with hC | hC
  · exact clausesAngle_true F hO C hC
  have hS : ¬ ParStr x F := fun h => hR (T24.Par.hasInwardMotion_par F h.1 h.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact clauseStr_true F 4 2 3 fun hD h => hS ⟨hD, Or.inl h⟩
  · exact clauseStr_true F 2 3 6 fun hD h => hS ⟨hD, Or.inr h⟩
  · exact clauseLevel_true F hR

/-- `clausesRegion` holds in the region that it describes. -/
theorem clausesRegion_true (F : S0xFac 9 s0x_S24 x) (hr : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (h : 0 < ⟪F.N 1, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 4, x 2 - x 3⟫ ∨ 0 ≤ ⟪F.N 2, x 3 - x 6⟫) :
    ∀ C ∈ clausesRegion, HoldsW (rhoW (geoF F)) C := by
  intro C hC
  simp only [clausesRegion, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact (holds_ng_fv_iff F 0 3 6).2 hr
  · have h1 := holds_fv_iff F 1 2 3
    have h2 := holds_ng_fv_iff F 4 2 3
    have h3 := holds_ng_fv_iff F 2 3 6
    simp only [HoldsW, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, evalW] at h1 h2 h3 ⊢
    rcases h with h | h | h
    · exact ⟨_, Or.inr (Or.inr rfl), h1.2 h⟩
    · exact ⟨_, Or.inl rfl, by
        by_contra hh; exact absurd (h2.1 (by simpa using hh)) (not_lt.2 h)⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by
        by_contra hh; exact absurd (h3.1 (by simpa using hh)) (not_lt.2 h)⟩

end Minimality.H24K.SAT
