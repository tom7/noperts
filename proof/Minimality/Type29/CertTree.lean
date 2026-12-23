module

public import Minimality.Type29.RimCertX
public import Minimality.Type29.ExchangeRegion
public import Minimality.Type29.Edge34B
public import Minimality.Type29.SlabH0

/-!
# Type 29: finite certificate trees

`Cert` is a finite case analysis on the failures of views, in terms of the shape only (the eight letters `a b h c e k s t`); the metric does not occur.

* `leaf`: a sign certificate from the twelve quadrilateral rims and the rows collected so far (`RimCertE`);
* `exch`: the two cases of the exchange of 3 and 4 at the view along the edge 34 (`exchange`);
* `rim`: any rim (a cycle of at least four vertices) at any view of its closed cone.  If the rim fails there, some alternating quadruple of its vertices has the depths of one pair weakly below those of the
  other pair: one case, with four new rows, for each quadruple.

`cert_sound`: a solid whose shape has a tree from the empty list of rows is not a Nopert.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.RimCerts12 Minimality.H29.RimCertsX

namespace Minimality.H29.CertTree

/-- The rows of one failure mode of the cycle `c` at the view `v`: the vertices at `B + b', B + d'` are weakly below those at `B, B + c'`. -/
def modeRows {m : ℕ} [NeZero m] (c : ZMod m → Fin 7) (v : Fin 3 → ℝ) (B : ZMod m) (b' c' d' : ℕ) : List Row :=
  [((c (B + b'), c B), v), ((c (B + b'), c (B + c')), v), ((c (B + d'), c B), v), ((c (B + d'), c (B + c')), v)]

/-- **Certificate trees.**  `Cert … E`: the rows `E` cannot hold together for a Nopert of this shape. -/
inductive Cert (a b h c e k s t : ℝ) : List Row → Prop
  | leaf {E : List Row} (R : RimCertE a b h c e k s t E.get) : Cert a b h c e k s t E
  | exch {E : List Row} (ha : h < a) (hM : b * k + h * e < a * e + b * c)
      (hA : Cert a b h c e k s t (((5, 6), v34) :: ((5, 0), v34) :: E))
      (hB : Cert a b h c e k s t (((6, 5), v34) :: ((0, 2), v34) :: E)) : Cert a b h c e k s t E
  | rim {E : List Row} {m : ℕ} [NeZero m] (hm : 4 ≤ m) (cyc : ZMod m → Fin 7) (hc : Function.Injective cyc)
      (U D : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S29 cyc U D) (v I : Fin 3 → ℝ)
      (hU : ∀ i ∈ U, 0 ≤ ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < ffp a b h c e k s t (I 0) (I 1) (I 2) i)
      (hD : ∀ i ∈ D, ffp a b h c e k s t (v 0) (v 1) (v 2) i ≤ 0 ∧ ffp a b h c e k s t (I 0) (I 1) (I 2) i < 0)
      (hmode : ∀ (B : ZMod m) (b' c' d' : ℕ), 0 < b' → b' < c' → c' < d' → d' < m →
        Cert a b h c e k s t (modeRows cyc v B b' c' d' ++ E)) : Cert a b h c e k s t E

variable {x : Fin 7 → ℝ³}

/-- The row `z_i ≤ z_j` at its view. -/
def Holds (N : NF29 x) (r : Row) : Prop :=
  ⟪x r.1.1, Y N (r.2 0) (r.2 1) (r.2 2)⟫ ≤ ⟪x r.1.2, Y N (r.2 0) (r.2 1) (r.2 2)⟫

/-- A rim of at least four vertices that fails at a view of its closed cone has a failure mode there. -/
theorem rim_mode (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    {m : ℕ} [NeZero m] (hm : 4 ≤ m) {cyc : ZMod m → Fin 7} (hc : Function.Injective cyc) {U D : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S29 cyc U D) {v I : Fin 3 → ℝ}
    (hU : ∀ i ∈ U, 0 ≤ ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < ffp a b h c e k s t (I 0) (I 1) (I 2) i)
    (hD : ∀ i ∈ D, ffp a b h c e k s t (v 0) (v 1) (v 2) i ≤ 0 ∧ ffp a b h c e k s t (I 0) (I 1) (I 2) i < 0) :
    ∃ (B : ZMod m) (b' c' d' : ℕ), 0 < b' ∧ b' < c' ∧ c' < d' ∧ d' < m ∧ ∀ r ∈ modeRows cyc v B b' c' d', Holds N r := by
  by_contra hcon
  push Not at hcon
  have hD2 := stageG_D2pos N
  have key : ∀ (w : Fin 3 → ℝ) (i : Fin 9), ⟪(s0x_fac29 N.facets).N i, Y N (w 0) (w 1) (w 2)⟫ =
      N.D ^ 2 * ffp a b h c e k s t (w 0) (w 1) (w 2) i := by
    intro w i; rw [inner_Y, ff_eq L]
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) hm hc hcyc
    (Y N (v 0) (v 1) (v 2)) (Y N (I 0) (I 1) (I 2)) 0 (fun i hi => ?_) (fun i hi => ?_) ?_))
  · obtain ⟨h1, h2⟩ := hU i hi
    rw [key, key]
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (mul_pos hD2 h1)
    · exact Or.inr ⟨by rw [← h1, mul_zero], Or.inl (mul_pos hD2 h2)⟩
  · obtain ⟨h1, h2⟩ := hD i hi
    rw [key, key]
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (neg_pos.2 (mul_neg_of_pos_of_neg hD2 h1))
    · exact Or.inr ⟨by rw [h1, mul_zero, neg_zero], Or.inl (neg_pos.2 (mul_neg_of_pos_of_neg hD2 h2))⟩
  · intro B b' c' d' hb hbc hcd hd
    refine lexClause_of_notM fun ⟨h1, h2, h3, h4⟩ => ?_
    obtain ⟨r, hr, hnr⟩ := hcon B b' c' d' hb hbc hcd hd
    apply hnr
    simp only [modeRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]

end Minimality.H29.CertTree
