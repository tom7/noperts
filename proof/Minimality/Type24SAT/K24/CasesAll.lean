module

public import Minimality.Type24SAT.K24.CasesSplit
public import Minimality.Type24SAT.K24.Cube5
public import Minimality.Type24SAT.K24.StrS2
public import Minimality.Type24SAT.K24.ParOffOB1
public import Minimality.Sym24Transport

@[expose] public section

/-!
# Type 24, off `OB1`: the class clauses of the single core ALL

The core `ALL` (`LinkALL`) refutes "type 24, `[0126] < 0`, some face angle at `1` acute, not locally Rupert" from the clauses of this file.
Each is true of a shape that is not locally Rupert, because its negation is a stratum with a hand proof:
* `clauseOB1`: some face angle at `1` is acute (the only hypothesis);
* `clauseStrE`, `clauseStrC`: the parallel stratum (`Par.isLocallyRupert_par`);
* `clauseCS`, `clauseLV`: a cube corner at `5` (`Cube5.csl5_strict`, `Cube5.csl5_level`), and the images under `pi24`;
* `clauseS2`: `03` orthogonal to the plane `2456`, `01` orthogonal to `26` (`S2.s2_rupert`), and the image.
The views are the edges `0 = 01`, `2 = 03`, `3 = 04`, `4 = 05`, `6 = 12`, `10 = 16`, `13 = 25`, `14 = 26`, `15 = 34`, `16 = 35`, `19 = 46`.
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
/-- The two literals of `⟪d e, d f⟫ ≠ 0`. -/
def neT (e f : Nat) : List LitW := [(true, base (tp e f)), (true, base (tq e f))]

open V W in
/-- Cube corner at `5`, `1` and `6` lower than `2`, `4` beyond `3`: excluded. -/
def clauseCS : List LitW :=
  neT 4 13 ++ neT 4 16 ++ neT 13 16 ++ [(false, base (tq 6 13)), (false, base (tp 13 14)), (false, base (tq 15 16))]

open V W in
/-- The `pi24` image of `clauseCS`: cube corner at `4`. -/
def clauseCS' : List LitW :=
  neT 3 19 ++ neT 3 15 ++ neT 15 19 ++ [(false, base (tp 10 19)), (false, base (tp 14 19)), (false, base (tq 15 16))]

open V W in
/-- Cube corner at `5`, `1`, `2`, `6` level, `46` orthogonal to the quad, `4` beyond `3`: excluded. -/
def clauseLV : List LitW :=
  neT 4 13 ++ neT 4 16 ++ neT 13 16 ++ neT 6 13 ++ neT 13 14 ++ neT 3 19 ++ neT 4 19 ++ [(false, base (tq 15 16))]

open V W in
/-- The `pi24` image of `clauseLV`. -/
def clauseLV' : List LitW :=
  neT 3 19 ++ neT 3 15 ++ neT 15 19 ++ neT 10 19 ++ neT 14 19 ++ neT 4 13 ++ neT 3 13 ++ [(false, base (tq 15 16))]

open V W in
/-- `03` orthogonal to the plane `2456`, `01` orthogonal to `26`, angle `0-1-2` obtuse: excluded. -/
def clauseS2 : List LitW :=
  [(true, base (fv 3 2 6)), (true, base (ng (fv 3 2 6)))] ++ neT 0 14 ++ neT 2 13 ++ neT 2 14 ++ neT 2 19 ++ [(false, base (tp 0 6))]

open V W in
/-- The `pi24` image of `clauseS2`: angle `0-1-6` obtuse. -/
def clauseS2' : List LitW :=
  [(true, base (fv 3 2 6)), (true, base (ng (fv 3 2 6)))] ++ neT 0 14 ++ neT 2 13 ++ neT 2 14 ++ neT 2 19 ++ [(false, base (tp 0 10))]

/-- The class clauses of the core ALL. -/
def clausesAll : List (List LitW) :=
  [clauseOB1, clauseStrE, clauseStrC, clauseCS, clauseCS', clauseLV, clauseLV', clauseS2, clauseS2']

/-- The edge vectors of the views in use. -/
private theorem vvs (F : S0xFac 9 s0x_S24 x) :
    (geoF F).vv 0 = x 0 - x 1 ∧ (geoF F).vv 2 = x 0 - x 3 ∧ (geoF F).vv 3 = x 0 - x 4 ∧ (geoF F).vv 4 = x 0 - x 5 ∧
    (geoF F).vv 6 = x 1 - x 2 ∧ (geoF F).vv 10 = x 1 - x 6 ∧ (geoF F).vv 13 = x 2 - x 5 ∧ (geoF F).vv 14 = x 2 - x 6 ∧
    (geoF F).vv 15 = x 3 - x 4 ∧ (geoF F).vv 16 = x 3 - x 5 ∧ (geoF F).vv 19 = x 4 - x 6 := by
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e4 : (geoF F).x 4 = x 4 := geoF_x F 4
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Geo.vv, Geo.dv, EA, EB, edges, e0, e1, e2, e3, e4, e5, e6]

/-- `neT e f` fails only if the two edges are orthogonal. -/
private theorem neT_zero (F : S0xFac 9 s0x_S24 x) {e f : Nat} {C : List LitW} (hs : neT e f ⊆ C)
    (h : ∀ l ∈ C, evalW (rhoW (geoF F)) l = false) : ⟪(geoF F).vv e, (geoF F).vv f⟫ = 0 := by
  have h1 := h _ (hs (List.mem_cons_self ..))
  have h2 := h _ (hs (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp [evalW, rhoW_base, rho] at h1 h2
  exact le_antisymm h1 h2

private theorem tp_pos (F : S0xFac 9 s0x_S24 x) {e f : Nat} {C : List LitW} (hs : (false, W.base (V.tp e f)) ∈ C)
    (h : ∀ l ∈ C, evalW (rhoW (geoF F)) l = false) : 0 < ⟪(geoF F).vv e, (geoF F).vv f⟫ := by
  have h1 := h _ hs
  simpa [evalW, rhoW_base, rho] using h1

private theorem tq_neg (F : S0xFac 9 s0x_S24 x) {e f : Nat} {C : List LitW} (hs : (false, W.base (V.tq e f)) ∈ C)
    (h : ∀ l ∈ C, evalW (rhoW (geoF F)) l = false) : ⟪(geoF F).vv e, (geoF F).vv f⟫ < 0 := by
  have h1 := h _ hs
  simpa [evalW, rhoW_base, rho] using h1

private theorem not_holds {g : Geo} {C : List LitW} (h : ¬ HoldsW (rhoW g) C) :
    ∀ l ∈ C, evalW (rhoW g) l = false := fun l hl => by
  by_contra hc; exact h ⟨l, hl, by simpa using hc⟩

/-! ### The clauses hold for a shape that is not locally Rupert -/

/-- `clauseCS` holds. -/
private theorem clauseCS_true (F : S0xFac 9 s0x_S24 x) (hR : ¬ IsLocallyRupert (univ.image x)) : HoldsW (rhoW (geoF F)) clauseCS := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have a4_13 := neT_zero F (e := 4) (f := 13) (by decide) h
  rw [v4, v13] at a4_13
  have a4_16 := neT_zero F (e := 4) (f := 16) (by decide) h
  rw [v4, v16] at a4_16
  have a13_16 := neT_zero F (e := 13) (f := 16) (by decide) h
  rw [v13, v16] at a13_16
  have a13_14 := tp_pos F (e := 13) (f := 14) (by decide) h
  rw [v13, v14] at a13_14
  have a6_13 := tq_neg F (e := 6) (f := 13) (by decide) h
  rw [v6, v13] at a6_13
  have a15_16 := tq_neg F (e := 15) (f := 16) (by decide) h
  rw [v15, v16] at a15_16
  exact hR (Cube5.csl5_strict F (H24.SAT.inj_of_fac F)
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a4_13 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a4_16 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a13_16 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a6_13 ⊢; linarith) 
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a13_14 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a15_16 ⊢; linarith))

/-- `clauseCS'` holds. -/
private theorem clauseCS'_true (F : S0xFac 9 s0x_S24 x) (hR : ¬ IsLocallyRupert (univ.image x)) : HoldsW (rhoW (geoF F)) clauseCS' := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have a3_19 := neT_zero F (e := 3) (f := 19) (by decide) h
  rw [v3, v19] at a3_19
  have a3_15 := neT_zero F (e := 3) (f := 15) (by decide) h
  rw [v3, v15] at a3_15
  have a15_19 := neT_zero F (e := 15) (f := 19) (by decide) h
  rw [v15, v19] at a15_19
  have a10_19 := tp_pos F (e := 10) (f := 19) (by decide) h
  rw [v10, v19] at a10_19
  have a14_19 := tp_pos F (e := 14) (f := 19) (by decide) h
  rw [v14, v19] at a14_19
  have a15_16 := tq_neg F (e := 15) (f := 16) (by decide) h
  rw [v15, v16] at a15_16
  exact hR (T24.Sym.isLocallyRupert_of_comp_pi24 (Cube5.csl5_strict (T24.Sym.sym24 F) (H24.SAT.inj_of_fac (T24.Sym.sym24 F))
    (by show ⟪x 6 - x 4, x 0 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a3_19 ⊢; linarith) 
    (by show ⟪x 3 - x 4, x 0 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a3_15 ⊢; linarith) 
    (by show ⟪x 6 - x 4, x 3 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a15_19 ⊢; linarith) 
    (by show ⟪x 1 - x 6, x 6 - x 4⟫ < 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a10_19 ⊢; linarith) 
    (by show ⟪x 2 - x 6, x 6 - x 4⟫ < 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a14_19 ⊢; linarith) 
    (by show 0 < ⟪x 5 - x 3, x 3 - x 4⟫; simp only [SignSAT.inn3, PiLp.sub_apply] at a15_16 ⊢; linarith)))

/-- `clauseLV` holds. -/
private theorem clauseLV_true (F : S0xFac 9 s0x_S24 x) (hR : ¬ IsLocallyRupert (univ.image x)) : HoldsW (rhoW (geoF F)) clauseLV := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have a4_13 := neT_zero F (e := 4) (f := 13) (by decide) h
  rw [v4, v13] at a4_13
  have a4_16 := neT_zero F (e := 4) (f := 16) (by decide) h
  rw [v4, v16] at a4_16
  have a13_16 := neT_zero F (e := 13) (f := 16) (by decide) h
  rw [v13, v16] at a13_16
  have a6_13 := neT_zero F (e := 6) (f := 13) (by decide) h
  rw [v6, v13] at a6_13
  have a13_14 := neT_zero F (e := 13) (f := 14) (by decide) h
  rw [v13, v14] at a13_14
  have a3_19 := neT_zero F (e := 3) (f := 19) (by decide) h
  rw [v3, v19] at a3_19
  have a4_19 := neT_zero F (e := 4) (f := 19) (by decide) h
  rw [v4, v19] at a4_19
  have a15_16 := tq_neg F (e := 15) (f := 16) (by decide) h
  rw [v15, v16] at a15_16
  exact hR (Cube5.csl5_level F (H24.SAT.inj_of_fac F)
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a4_13 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a4_16 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a13_16 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a6_13 ⊢; linarith) 
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a13_14 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a3_19 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a4_19 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a15_16 ⊢; linarith))

/-- `clauseLV'` holds. -/
private theorem clauseLV'_true (F : S0xFac 9 s0x_S24 x) (hR : ¬ IsLocallyRupert (univ.image x)) : HoldsW (rhoW (geoF F)) clauseLV' := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have a3_19 := neT_zero F (e := 3) (f := 19) (by decide) h
  rw [v3, v19] at a3_19
  have a3_15 := neT_zero F (e := 3) (f := 15) (by decide) h
  rw [v3, v15] at a3_15
  have a15_19 := neT_zero F (e := 15) (f := 19) (by decide) h
  rw [v15, v19] at a15_19
  have a10_19 := neT_zero F (e := 10) (f := 19) (by decide) h
  rw [v10, v19] at a10_19
  have a14_19 := neT_zero F (e := 14) (f := 19) (by decide) h
  rw [v14, v19] at a14_19
  have a4_13 := neT_zero F (e := 4) (f := 13) (by decide) h
  rw [v4, v13] at a4_13
  have a3_13 := neT_zero F (e := 3) (f := 13) (by decide) h
  rw [v3, v13] at a3_13
  have a15_16 := tq_neg F (e := 15) (f := 16) (by decide) h
  rw [v15, v16] at a15_16
  exact hR (T24.Sym.isLocallyRupert_of_comp_pi24 (Cube5.csl5_level (T24.Sym.sym24 F) (H24.SAT.inj_of_fac (T24.Sym.sym24 F))
    (by show ⟪x 6 - x 4, x 0 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a3_19 ⊢; linarith) 
    (by show ⟪x 3 - x 4, x 0 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a3_15 ⊢; linarith) 
    (by show ⟪x 6 - x 4, x 3 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a15_19 ⊢; linarith) 
    (by show ⟪x 1 - x 6, x 6 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a10_19 ⊢; linarith) 
    (by show ⟪x 2 - x 6, x 6 - x 4⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a14_19 ⊢; linarith) 
    (by show ⟪x 5 - x 0, x 2 - x 5⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a4_13 ⊢; linarith) 
    (by show ⟪x 4 - x 0, x 2 - x 5⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a3_13 ⊢; linarith) 
    (by show 0 < ⟪x 5 - x 3, x 3 - x 4⟫; simp only [SignSAT.inn3, PiLp.sub_apply] at a15_16 ⊢; linarith)))

/-- `clauseS2` holds: as `0-1-2` is obtuse and `01` orthogonal to `26`, the acute angle at `1` is `2-1-6`. -/
private theorem clauseS2_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) (hR : ¬ IsLocallyRupert (univ.image x)) :
    HoldsW (rhoW (geoF F)) clauseS2 := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have d1 := h (true, W.base (V.fv 3 2 6)) (by decide)
  have d2 := h (true, W.base (V.ng (V.fv 3 2 6))) (by decide)
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [evalW, rhoW_base, rho, Geo.atom, e2, e6, n3] at d1 d2
  have dD : ⟪F.N 3, x 2 - x 6⟫ = 0 := le_antisymm (by simpa using d1) (by simpa using d2)
  have a0_14 := neT_zero F (e := 0) (f := 14) (by decide) h
  rw [v0, v14] at a0_14
  have a2_13 := neT_zero F (e := 2) (f := 13) (by decide) h
  rw [v2, v13] at a2_13
  have a2_14 := neT_zero F (e := 2) (f := 14) (by decide) h
  rw [v2, v14] at a2_14
  have a2_19 := neT_zero F (e := 2) (f := 19) (by decide) h
  rw [v2, v19] at a2_19
  have a0_6 := tp_pos F (e := 0) (f := 6) (by decide) h
  rw [v0, v6] at a0_6
  have ac : 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
    by_contra hc
    refine hO ⟨?_, ?_, not_lt.1 hc⟩ <;> simp only [SignSAT.inn3, PiLp.sub_apply] at a0_14 a0_6 ⊢ <;> linarith
  exact hR (S2.s2_rupert F (by simp only [SignSAT.inn3, PiLp.sub_apply] at a2_13 ⊢; linarith) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a2_14 ⊢; linarith)
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a2_19 ⊢; linarith)
    (by rw [← neg_sub (x 2) (x 6), inner_neg_right, dD, neg_zero]) (by simp only [SignSAT.inn3, PiLp.sub_apply] at a0_14 ⊢; linarith)
    (by simp only [SignSAT.inn3, PiLp.sub_apply] at a0_6 ⊢; linarith) ac)

/-- `clauseS2'` holds: as `0-1-6` is obtuse and `01` orthogonal to `26`, the acute angle at `1` is `2-1-6`. -/
private theorem clauseS2'_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) (hR : ¬ IsLocallyRupert (univ.image x)) :
    HoldsW (rhoW (geoF F)) clauseS2' := by
  by_contra hn
  have h := not_holds hn
  obtain ⟨v0, v2, v3, v4, v6, v10, v13, v14, v15, v16, v19⟩ := vvs F
  have d1 := h (true, W.base (V.fv 3 2 6)) (by decide)
  have d2 := h (true, W.base (V.ng (V.fv 3 2 6))) (by decide)
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  have n3 : (geoF F).N 3 = F.N 3 := geoF_N F 3
  simp [evalW, rhoW_base, rho, Geo.atom, e2, e6, n3] at d1 d2
  have dD : ⟪F.N 3, x 2 - x 6⟫ = 0 := le_antisymm (by simpa using d1) (by simpa using d2)
  have a0_14 := neT_zero F (e := 0) (f := 14) (by decide) h
  rw [v0, v14] at a0_14
  have a2_13 := neT_zero F (e := 2) (f := 13) (by decide) h
  rw [v2, v13] at a2_13
  have a2_14 := neT_zero F (e := 2) (f := 14) (by decide) h
  rw [v2, v14] at a2_14
  have a2_19 := neT_zero F (e := 2) (f := 19) (by decide) h
  rw [v2, v19] at a2_19
  have a0_10 := tp_pos F (e := 0) (f := 10) (by decide) h
  rw [v0, v10] at a0_10
  have ac : 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
    by_contra hc
    refine hO ⟨?_, ?_, not_lt.1 hc⟩ <;> simp only [SignSAT.inn3, PiLp.sub_apply] at a0_14 a0_10 ⊢ <;> linarith
  exact hR (T24.Sym.isLocallyRupert_of_comp_pi24 (S2.s2_rupert (T24.Sym.sym24 F)
    (by show ⟪x 3 - x 0, x 4 - x 6⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a2_19 ⊢; linarith)
    (by show ⟪x 3 - x 0, x 2 - x 6⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a2_14 ⊢; linarith)
    (by show ⟪x 3 - x 0, x 2 - x 5⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a2_13 ⊢; linarith)
    (by show ⟪F.N 3, x 2 - x 6⟫ = 0; exact dD)
    (by show ⟪x 1 - x 0, x 2 - x 6⟫ = 0; simp only [SignSAT.inn3, PiLp.sub_apply] at a0_14 ⊢; linarith)
    (by show 0 < ⟪x 1 - x 0, x 6 - x 1⟫; simp only [SignSAT.inn3, PiLp.sub_apply] at a0_10 ⊢; linarith)
    (by show 0 < ⟪x 6 - x 1, x 2 - x 1⟫; rw [real_inner_comm]; exact ac)))

/-- **The class clauses hold** for a shape off `OB1` that is not locally Rupert. -/
theorem clausesAll_true (F : S0xFac 9 s0x_S24 x) (hO : ¬ OB1 x) (hR : ¬ IsLocallyRupert (univ.image x)) :
    ∀ C ∈ clausesAll, HoldsW (rhoW (geoF F)) C := by
  have hS : ¬ ParStr x F := fun h => hR (T24.Par.isLocallyRupert_par F h.1 h.2)
  have h1 := clausesOne_true F hO hS
  intro C hC
  simp only [clausesAll, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ (by simp [clausesOne])
  · exact h1 _ (by simp [clausesOne])
  · exact h1 _ (by simp [clausesOne])
  · exact clauseCS_true F hR
  · exact clauseCS'_true F hR
  · exact clauseLV_true F hR
  · exact clauseLV'_true F hR
  · exact clauseS2_true F hO hR
  · exact clauseS2'_true F hO hR

end Minimality.H24K.SAT
