module

public import Minimality.Type29.Arc6

/-!
# Type 29: the exchange of 3 and 4

At the view `P = x3 - x4` the facets 234 and 346 are edge-on.  Tilted to one side the rim is 20564, to the other side 20563.  Neither gives an inward motion, so the
depths `z_i = ⟪x i, P⟫` satisfy `z6 ≤ z5`, `z0 ≤ z5`, `z0 ≤ z2` (case A) or `z5 ≤ z6`, `z2 ≤ z0`, `z5 ≤ z0` (case B): `exchange2`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1 Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29.Exchange

variable {x : Fin 7 → ℝ³}

open StageG QuadView

/-- `r` or `s` is strictly below `p` or `q` in depth: the clause of the quadruple holds. -/
def Cl (d : ZMod 5 → ℝ) (p q r s : ZMod 5) : Prop :=
  d r < d p ∨ d r < d q ∨ d s < d p ∨ d s < d q

/-- All ten clauses of a 5-cycle. -/
def Cls (d : ZMod 5 → ℝ) : Prop :=
  Cl d 1 3 0 2 ∧ Cl d 0 2 1 3 ∧ Cl d 1 4 0 2 ∧ Cl d 0 2 1 4 ∧ Cl d 1 4 0 3 ∧ Cl d 0 3 1 4 ∧
  Cl d 2 4 0 3 ∧ Cl d 0 3 2 4 ∧ Cl d 2 4 1 3 ∧ Cl d 1 3 2 4

private theorem clause_of_Cl {p q r s b d1 d2 : ℝ³}
    (h : ⟪r, b⟫ < ⟪p, b⟫ ∨ ⟪r, b⟫ < ⟪q, b⟫ ∨ ⟪s, b⟫ < ⟪p, b⟫ ∨ ⟪s, b⟫ < ⟪q, b⟫) :
    LexClause p q r s b d1 d2 := by
  refine lexClause_of_notM ?_
  rintro ⟨a1, a2, a3, a4⟩
  rcases h with h | h | h | h <;> linarith

/-- Proves the signs of the facings of views and tilts: `defs` are the definitions to unfold (the table of the signs), and every sign follows by linear
arithmetic from the hypotheses and the given facts, or with `only` from the given facts. -/
macro "facing_lex" o:"only"? "[" defs:ident,* "]" "[" ts:term,* "]" : tactic => `(tactic| (
  intro i
  fin_cases i <;> simp only [$[$defs:ident],*, ffp, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Finset.mem_insert,
    Finset.mem_singleton, or_self, or_true, true_or, reduceIte] <;>
  first
  | exact Or.inl (by linarith $[only%$o]? [$ts,*])
  | exact Or.inr ⟨by linarith $[only%$o]? [$ts,*], by linarith $[only%$o]? [$ts,*]⟩
  | exact Or.inr ⟨by linarith $[only%$o]? [$ts,*], Or.inl (by linarith $[only%$o]? [$ts,*])⟩
  | exact Or.inr ⟨by linarith $[only%$o]? [$ts,*], Or.inr ⟨by linarith $[only%$o]? [$ts,*], by linarith $[only%$o]? [$ts,*]⟩⟩))

/-- **A 5-rim at a view `v`, tilted by `d`, fails one of its clauses.** -/
theorem rim5 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {r : ZMod 5 → Fin 7}
    (hr : Function.Injective r) {U D : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S29 r U D) (hUD : ∀ i ∈ D, i ∉ U) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ U then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ U then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ U then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    ¬ Cls (fun i => ⟪x (r i), Y N (v 0) (v 1) (v 2)⟫) := by
  rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  have hD2 := stageG_D2pos N
  have key : ∀ (w : Fin 3 → ℝ) (i : Fin 9), ⟪(s0x_fac29 N.facets).N i, Y N (w 0) (w 1) (w 2)⟫ =
      N.D ^ 2 * ffp a b h c e k s t (w 0) (w 1) (w 2) i := by
    intro w i; rw [inner_Y, ff_eq L]
  refine hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj (GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 5) (by norm_num) hr hcyc
    (Y N (v 0) (v 1) (v 2)) (Y N (d 0) (d 1) (d 2)) 0 (fun i hi => ?_) (fun i hi => ?_) (GenQuad.clauses_five (p := fun i => x (r i)) (clause_of_Cl c1)
      (clause_of_Cl c2) (clause_of_Cl c3) (clause_of_Cl c4) (clause_of_Cl c5) (clause_of_Cl c6) (clause_of_Cl c7) (clause_of_Cl c8) (clause_of_Cl c9) (clause_of_Cl c10))))
  · have h := hv i
    simp only [hi, ite_true, one_mul] at h
    exact (Up_of_p L (h.elim Or.inl fun h => h.1.lt_or_eq.imp_right fun h0 => ⟨h0.symm, by unfold tl; rw [key]; exact mul_pos hD2 h.2⟩)).lex
  · have h := hv i
    simp only [hUD i hi, ite_false, neg_one_mul, Left.neg_pos_iff, Left.nonneg_neg_iff] at h
    exact (Dn_of_p L (h.elim Or.inl fun h => h.1.lt_or_eq.imp_right fun h0 => ⟨h0, by unfold tl; rw [key]; exact mul_neg_of_pos_of_neg hD2 h.2⟩)).lex

/-- `⟪B, P⟫ < 0 < ⟪U, P⟫`. -/
theorem signsP (N : NF29 x) (hOB : OB6 x) : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 ∧ 0 < ⟪x 3 - x 6, x 3 - x 4⟫ := by
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have huu : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
  exact ⟨by rw [eP, inner_sub_right, real_inner_comm]; linarith [hOB.1], by rw [eP, inner_sub_right]; linarith [hOB.1]⟩

/-- The two rims at `P`. -/
def rim1 : ZMod 5 → Fin 7 := ![2, 0, 5, 6, 4]
def rim2 : ZMod 5 → Fin 7 := ![2, 0, 5, 6, 3]
/-- The facets that are up on the rims 20564 and 20563. -/
def up1 : Finset (Fin 9) := {0, 1, 4, 5}
def up2 : Finset (Fin 9) := {0, 1, 4, 5, 6, 7}

private theorem orders {z0 z2 z3 z4 z5 z6 : ℝ} {d1 d2 : ZMod 5 → ℝ} (h1 : ¬ Cls d1) (h2 : ¬ Cls d2) (h36 : z6 < z3) (h46 : z4 < z6)
    (e1 : d1 = ![-z2, -z0, -z5, -z6, -z4]) (e2 : d2 = ![-z2, -z0, -z5, -z6, -z3]) :
    (z6 ≤ z5 ∧ z0 ≤ z5 ∧ z0 ≤ z2) ∨ (z5 ≤ z6 ∧ z2 ≤ z0 ∧ z5 ≤ z0) := by
  have a : d1 0 = -z2 ∧ d1 1 = -z0 ∧ d1 2 = -z5 ∧ d1 3 = -z6 ∧ d1 4 = -z4 := by subst e1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have b : d2 0 = -z2 ∧ d2 1 = -z0 ∧ d2 2 = -z5 ∧ d2 3 = -z6 ∧ d2 4 = -z3 := by subst e2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear e1 e2
  simp only [Cls, Cl, a, b, neg_lt_neg_iff] at h1 h2
  clear a b
  grind

/-- **The exchange of 3 and 4**, with three rows in each case. -/
theorem exchange2 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x)
    (h1 : N.h0 < -N.a0) (h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) :
    (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) ∨
    (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0) := by
  obtain ⟨o46, o36⟩ := signsP N hOB
  rw [inner_sub_left, sub_neg] at o46
  rw [inner_sub_left, sub_pos] at o36
  have dep : ∀ i, ⟪x i, Y N (-1) 0 1⟫ = -⟪x i, x 3 - x 4⟫ := by
    intro i; rw [show Y N (-1) 0 1 = -(x 3 - x 4) by simp only [Y]; module, inner_neg_right]
  simp only [inner_sub_left _ _ (x 3 - x 4), sub_nonneg, sub_nonpos]
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine orders (d1 := fun i => ⟪x (rim1 i), Y N (-1) 0 1⟫) (d2 := fun i => ⟪x (rim2 i), Y N (-1) 0 1⟫)
    (rim5 N hN L (U := up1) (D := {2, 3, 6, 7, 8}) (by decide) (by decide) (by decide) (v := ![-1, 0, 1]) (d := ![0, 0, 1]) (by facing_lex [up1] [N.hDG4, N.t345_0, N.hb2, N.hst, N.ht]))
    (rim5 N hN L (U := up2) (D := {2, 3, 8}) (by decide) (by decide) (by decide) (v := ![-1, 0, 1]) (d := ![0, 0, -1]) (by facing_lex [up2] [N.hDG4, N.t345_0, N.hb2, N.hst, N.ht])) o36 o46
    (by funext i; fin_cases i <;> exact dep _) (by funext i; fin_cases i <;> exact dep _)


end Minimality.H29.Exchange
