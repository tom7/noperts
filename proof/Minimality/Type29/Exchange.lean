module

public import Minimality.Type29.SlabTlt
public import Minimality.Type29.QuadViews

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29.Exchange

variable {x : Fin 7 → ℝ³}

open StageG StageGL5 QuadView

/-- `r` or `s` is strictly below `p` or `q` in depth: the clause of the quadruple holds. -/
def Cl (d : ZMod 5 → ℝ) (p q r s : ZMod 5) : Prop :=
  d r < d p ∨ d r < d q ∨ d s < d p ∨ d s < d q

/-- All ten clauses of a 5-cycle. -/
def Cls (d : ZMod 5 → ℝ) : Prop :=
  Cl d 1 3 0 2 ∧ Cl d 0 2 1 3 ∧ Cl d 1 4 0 2 ∧ Cl d 0 2 1 4 ∧ Cl d 1 4 0 3 ∧ Cl d 0 3 1 4 ∧
  Cl d 2 4 0 3 ∧ Cl d 0 3 2 4 ∧ Cl d 2 4 1 3 ∧ Cl d 1 3 2 4

local macro "cls_tac" : tactic =>
  `(tactic| (
    unfold Cls Cl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; left; linarith) | (right; right; right; linarith)))

/-- Rim `2 0 5 6 4`: depths ascend along `0, 5, 6, 4` (in the `b`-depth). -/
theorem rim1_cls (d : ZMod 5 → ℝ) (h12 : d 1 < d 2) (h23 : d 2 < d 3) (h34 : d 3 < d 4) : Cls d := by
  cls_tac

/-- Rim `2 0 5 6 3`, clause (2). -/
theorem rim2a_cls (d : ZMod 5 → ℝ) (h01 : d 0 < d 1) (h32 : d 3 < d 2) (h43 : d 4 < d 3) : Cls d := by
  cls_tac

/-- Rim `2 0 5 6 3`, clause (3). -/
theorem rim2b_cls (d : ZMod 5 → ℝ) (h01 : d 0 < d 1) (h12 : d 1 < d 2) (h43 : d 4 < d 3) : Cls d := by
  cls_tac

private theorem clause_of_Cl {p q r s b d1 d2 : ℝ³}
    (h : ⟪r, b⟫ < ⟪p, b⟫ ∨ ⟪r, b⟫ < ⟪q, b⟫ ∨ ⟪s, b⟫ < ⟪p, b⟫ ∨ ⟪s, b⟫ < ⟪q, b⟫) :
    LexClause p q r s b d1 d2 := by
  refine lexClause_of_notM ?_
  rintro ⟨a1, a2, a3, a4⟩
  rcases h with h | h | h | h <;> linarith

/-- Generic leaf: a 5-rim with facing signs at `b = Y N (-1) 0 1` (tilt `w`) and all clauses. -/
theorem core (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {c : ZMod 5 → Fin 7}
    (hc : Function.Injective c) {Us Ds : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S29 c Us Ds) (w : ℝ³)
    (hU : ∀ t ∈ Us, Up N (-1) 0 1 w t) (hD : ∀ t ∈ Ds, QuadView.Dn N (-1) 0 1 w t)
    (hcl : Cls (fun i => ⟪x (c i), Y N (-1) 0 1⟫)) : False := by
  suffices hL : LexAny29 (s0x_fac29 N.facets) from hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hL)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hcl
  refine GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 5) (by norm_num) hc hcyc (Y N (-1) 0 1) w 0
    (fun t ht => (hU t ht).lex) (fun t ht => (hD t ht).lex) ?_
  exact GenQuad.clauses_five (p := fun i => x (c i)) (clause_of_Cl c1) (clause_of_Cl c2) (clause_of_Cl c3)
    (clause_of_Cl c4) (clause_of_Cl c5) (clause_of_Cl c6) (clause_of_Cl c7) (clause_of_Cl c8)
    (clause_of_Cl c9) (clause_of_Cl c10)

/-- Facet signs at `b = Y N (-1) 0 1 = x4 - x3`. -/
theorem ffb (N : NF29 x) (h1 : N.h0 < -N.a0)
    (h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) :
    0 < ff N (-1) 0 1 0 ∧ 0 < ff N (-1) 0 1 1 ∧ ff N (-1) 0 1 2 < 0 ∧ ff N (-1) 0 1 3 < 0 ∧
    0 < ff N (-1) 0 1 4 ∧ 0 < ff N (-1) 0 1 5 ∧ ff N (-1) 0 1 6 = 0 ∧ ff N (-1) 0 1 7 = 0 ∧
    ff N (-1) 0 1 8 < 0 := by
  have a := N.hDG4
  have b := N.t345_0
  have c := N.hb2
  have d := N.hst
  rw [ff_0, ff_1, ff_2, ff_3, ff_4, ff_5, ff_6, ff_7, ff_8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (norm_num; linarith) | norm_num

theorem tilts (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 6, Y N 0 0 1⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 7, Y N 0 0 1⟫ < 0 ∧
    0 < ⟪(s0x_fac29 N.facets).N 6, Y N 0 0 (-1)⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, Y N 0 0 (-1)⟫ := by
  have hD := stageG_D2pos N
  have he := N.hb2
  have ht := N.ht
  simp only [inner_Y, ff_6, ff_7]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos hD (neg_pos.2 he), mul_pos hD ht]

theorem depth_OB (N : NF29 x) (hOB : OB6 x) :
    ⟪x 6, x 3 - x 4⟫ < ⟪x 3, x 3 - x 4⟫ ∧ ⟪x 4, x 3 - x 4⟫ < ⟪x 6, x 3 - x 4⟫ := by
  have hU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have h34 := hOB.1
  have e : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by abel
  have k3 : ⟪x 3, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫ = ⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 6, x 4 - x 6⟫ := by
    rw [← inner_sub_left, e, inner_sub_right]
  have k4 : ⟪x 4, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫ = ⟪x 4 - x 6, x 3 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ := by
    rw [← inner_sub_left, e, inner_sub_right]
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at k4
  constructor <;> linarith

def rim1 : ZMod 5 → Fin 7 := ![2, 0, 5, 6, 4]
def rim2 : ZMod 5 → Fin 7 := ![2, 0, 5, 6, 3]

theorem rim1_inj : Function.Injective rim1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
theorem rim2_inj : Function.Injective rim2 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem rim1_cyc : S0xCycUD s0x_S29 rim1 ({0, 1, 4, 5} : Finset (Fin 9)) ({2, 3, 6, 7, 8} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide
theorem rim2_cyc : S0xCycUD s0x_S29 rim2 ({0, 1, 4, 5, 6, 7} : Finset (Fin 9)) ({2, 3, 8} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

theorem exchange (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x)
    (h1 : N.h0 < -N.a0) (h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) :
    (0 < ⟪x 5 - x 6, x 3 - x 4⟫ → ⟪x 0, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫) ∧
    (⟪x 5 - x 6, x 3 - x 4⟫ < 0 → ⟪x 2, x 3 - x 4⟫ ≤ ⟪x 0, x 3 - x 4⟫) ∧
    (⟪x 5 - x 6, x 3 - x 4⟫ = 0 → ¬ (⟪x 5, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ ∧
      ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫)) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := ffb N h1 h2
  obtain ⟨dn6, dn7, up6, up7⟩ := tilts N
  obtain ⟨o36, o46⟩ := depth_OB N hOB
  have Yb : Y N (-1) 0 1 = -(x 3 - x 4) := by simp only [Y]; module
  have dep : ∀ i, ⟪x i, Y N (-1) 0 1⟫ = -⟪x i, x 3 - x 4⟫ := by
    intro i; rw [Yb, inner_neg_right]
  have hsub : ⟪x 5 - x 6, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫ := inner_sub_left _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    by_contra hn
    refine core N hN rim1_inj rim1_cyc (Y N 0 0 1) ?_ ?_ (rim1_cls _ ?_ ?_ ?_)
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [Or.inl f0, Or.inl f1, Or.inl f4, Or.inl f5]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl f2, Or.inl f3, Or.inr ⟨f6, dn6⟩, Or.inr ⟨f7, dn7⟩, Or.inl f8]
    · show ⟪x 0, Y N (-1) 0 1⟫ < ⟪x 5, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 5, Y N (-1) 0 1⟫ < ⟪x 6, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 6, Y N (-1) 0 1⟫ < ⟪x 4, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
  · intro hp
    by_contra hn
    refine core N hN rim2_inj rim2_cyc (Y N 0 0 (-1)) ?_ ?_ (rim2a_cls _ ?_ ?_ ?_)
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl f0, Or.inl f1, Or.inl f4, Or.inl f5, Or.inr ⟨f6, up6⟩, Or.inr ⟨f7, up7⟩]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [Or.inl f2, Or.inl f3, Or.inl f8]
    · show ⟪x 2, Y N (-1) 0 1⟫ < ⟪x 0, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 6, Y N (-1) 0 1⟫ < ⟪x 5, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 3, Y N (-1) 0 1⟫ < ⟪x 6, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
  · intro _ ⟨ha, hb⟩
    refine core N hN rim2_inj rim2_cyc (Y N 0 0 (-1)) ?_ ?_ (rim2b_cls _ ?_ ?_ ?_)
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl f0, Or.inl f1, Or.inl f4, Or.inl f5, Or.inr ⟨f6, up6⟩, Or.inr ⟨f7, up7⟩]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [Or.inl f2, Or.inl f3, Or.inl f8]
    · show ⟪x 2, Y N (-1) 0 1⟫ < ⟪x 0, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 0, Y N (-1) 0 1⟫ < ⟪x 5, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith
    · show ⟪x 3, Y N (-1) 0 1⟫ < ⟪x 6, Y N (-1) 0 1⟫
      rw [dep, dep]; linarith


end Minimality.H29.Exchange
