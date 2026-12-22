module

public import Minimality.G13Letter635
public import Minimality.ChainTails12
public import Minimality.G10Core3
public import Minimality.G10DUWire
public import Minimality.G11bCells2

@[expose] public section

/-!
# G11bT3Letter: reduction of `G11bT3'` to three level-chord letter residues

Letters (Hydrogen HT299): `f6 a2 b5 c3` (facet 235, chord 2-5, apex 3), `f4 a4 b6 c0` (facet 046, chord 4-6,
apex 0), `f8 a3 b6 c4` (facet 346, chord 3-6, apex 4), all at `x` (no mirror needed).
View `m = footVec (x a) (x b) (x c)` (apex to chord).  With `lam = footLam ..`:
* `innerFoot_gen`: `<N_t, m> = (1-lam)(f_t xa - f_t xc) + lam (f_t xb - f_t xc)` for every facet `t`.
* `inner_foot_neg`: `0 < lam < 1`, `c in t`, `a notin t or b notin t` give `<N_t, m> < 0`.
* `inner_foot_pos`: `0 <= lam <= 1` (none needed), `a, b in t`, `c notin t` give `0 < <N_t, m>`.
* `CaseRes`: one rim case: a set `W` of free facets facing up, the rest of the free facets down, the rim a
  `S0xCycUD` silhouette for `AP u W` against the rest, unimodal heights.  Signs of the automatic facets
  (`AP` up, `AN` down) are NOT hypotheses: they follow from `0 < lam < 1`.
* `lcRows_of_caseRes`: generic closer (via `lcRows_of_cyc`).
* `ResL1/2/3`, `g11bT3'_of_res`.
Letter 1: AP = {2}, AN = {3,7,8}, free {0,1,4,5}.  Letter 2: AP = {8}, AN = {0,1,2,3}, free {5,6,7}.
Letter 3: AP = {7}, AN = {3,4}, free {0,1,2,5,6}.  (`N0 . m > 0` etc. on letter 1 is NOT automatic.)
-/

namespace Minimality.G11bT3Letter

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

/-- Master identity for any chord `a b`, apex `c`, facet `t`. -/
theorem innerFoot_gen {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b c : Fin 7) :
    ⟪F.N t, footVec (x a) (x b) (x c)⟫ =
      (1 - footLam (x a) (x b) (x c)) * (F.f t (x a) - F.f t (x c)) +
        footLam (x a) (x b) (x c) * (F.f t (x b) - F.f t (x c)) := by
  unfold footVec
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem inner_foot_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7}
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (hc : c ∈ s0x_S24 t) (hab : a ∉ s0x_S24 t ∨ b ∉ s0x_S24 t) :
    ⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0 := by
  rw [innerFoot_gen, F.zero t c hc]
  have hle : ∀ q, F.f t (x q) ≤ 0 := fun q => by
    by_cases h : q ∈ s0x_S24 t
    · rw [F.zero t q h]
    · exact (F.neg t q h).le
  have a1 : 0 < 1 - footLam (x a) (x b) (x c) := by linarith
  have ha := hle a
  have hb := hle b
  rcases hab with h | h
  · have := F.neg t a h
    nlinarith [mul_pos a1 (neg_pos.2 this), mul_nonneg h0.le (neg_nonneg.2 hb)]
  · have := F.neg t b h
    nlinarith [mul_pos h0 (neg_pos.2 this), mul_nonneg a1.le (neg_nonneg.2 ha)]

theorem inner_foot_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 t) (hb : b ∈ s0x_S24 t) (hc : c ∉ s0x_S24 t) :
    0 < ⟪F.N t, footVec (x a) (x b) (x c)⟫ := by
  rw [innerFoot_gen, F.zero t a ha, F.zero t b hb]
  have := F.neg t c hc
  nlinarith

/-- One rim case of a letter residue (see the header). -/
def CaseRes {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (a b c : Fin 7) (AP Fr : Finset (Fin 9))
    {N : ℕ} [NeZero N] (r : ZMod (N + 1) → Fin 7) : Prop :=
  ∃ W : Finset (Fin 9), W ⊆ Fr ∧
    S0xCycUD s0x_S24 r (AP ∪ W) (Finset.univ \ (AP ∪ W)) ∧
    (∀ t ∈ W, 0 < ⟪F.N t, footVec (x a) (x b) (x c)⟫) ∧
    (∀ t ∈ Fr, t ∉ W → ⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0) ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x a) (x b) (x c)⟫) 0)

/-- Generic closer. -/
theorem lcRows_of_caseRes {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g : Fin 9} {a b c : Fin 7}
    (hfac : s0x_S24 f = {a, b, c}) (hab : a ≠ b)
    (hga : a ∈ s0x_S24 g) (hgb : b ∈ s0x_S24 g) (hgd : c ∉ s0x_S24 g)
    {AP AN Fr : Finset (Fin 9)}
    (hcov : ∀ t, t ∈ AP ∨ t ∈ AN ∨ t = f ∨ t ∈ Fr)
    (hAP : ∀ t ∈ AP, a ∈ s0x_S24 t ∧ b ∈ s0x_S24 t ∧ c ∉ s0x_S24 t)
    (hAN : ∀ t ∈ AN, c ∈ s0x_S24 t ∧ (a ∉ s0x_S24 t ∨ b ∉ s0x_S24 t))
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : ZMod (N + 1) → Fin 7} (hr : Function.Injective r)
    (hr0 : r 0 = a) (hr1 : r 1 = b) (hnod : ∀ i, r i ≠ c)
    (h : CaseRes F a b c AP Fr r) : LCRows F f a b c := by
  obtain ⟨W, hWF, hcyc, hW, hF, hUni⟩ := h
  refine lcRows_of_cyc F hfac hab hga hgb hgd hN hr hcyc hr0 hr1 hnod ?_ ?_ hUni
  · intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨p1, p2, p3⟩ := hAP t h
      exact inner_foot_pos F p1 p2 p3
    · exact hW t h
  · intro t ht htf
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at ht
    rcases hcov t with h | h | h | h
    · exact absurd h ht.1
    · obtain ⟨p1, p2⟩ := hAN t h
      exact inner_foot_neg F h0 h1 p1 p2
    · exact absurd h htf
    · exact hF t h ht.2

/-! ### Letter 1: `f6 a2 b5 c3` -/

/-! ### Letter 2: `f4 a4 b6 c0` -/

def rim2_1 : ZMod 4 → Fin 7 := ![4, 6, 2, 3]
theorem inj2_1 : Function.Injective rim2_1 := by decide
def rim2_2 : ZMod 5 → Fin 7 := ![4, 6, 1, 2, 3]
theorem inj2_2 : Function.Injective rim2_2 := by decide
def rim2_3 : ZMod 5 → Fin 7 := ![4, 6, 2, 5, 3]
theorem inj2_3 : Function.Injective rim2_3 := by decide
def rim2_4 : ZMod 6 → Fin 7 := ![4, 6, 1, 2, 5, 3]
theorem inj2_4 : Function.Injective rim2_4 := by decide

/-! ### Letter 3: `f8 a3 b6 c4` -/

/-! ### The reduction of `G11bT3'` -/

end Minimality.G11bT3Letter
