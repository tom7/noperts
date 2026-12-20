module

public import Minimality.Type29RimCertX
public import Minimality.Type29ExchangeRegion
public import Minimality.Type29Edge34B
public import Minimality.Type29SlabH0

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
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.RimCerts12 Minimality.H29.RimCertsX Minimality.H29.Extent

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

/-- **Soundness.**  The rows of a closed list cannot all hold for a Nopert of type 29 under `OB6`. -/
theorem cert_sound (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {E : List Row} (C : Cert a b h c e k s t E) :
    (∀ r ∈ E, Holds N r) → False := by
  induction C with
  | leaf R => exact fun hE => rim_certE_false N hN ha2 hb0 hOB L (fun r => hE _ (List.get_mem _ r)) R
  | @exch E ha hM _ _ iA iB =>
    intro hE
    obtain ⟨E1, E2, E3⟩ := Exchange.exchange N hN hOB (by rw [← L.hh, ← L.ha]; exact ha)
      (by rw [show N.h2 * N.b0 - N.h0 * N.b2 = b * k + h * e by rw [L.hb, L.hk, L.hh, L.he]; ring,
        show N.a0 * N.b2 - N.a2 * N.b0 = a * e + b * c by rw [L.ha, L.he, L.hc, L.hb]; ring]; exact hM)
    rw [inner_sub_left] at E1 E2 E3
    have cA : ⟪x 6, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫ → ⟪x 0, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫ → False := fun h1 h2 => by
      refine iA fun r hr => ?_
      rcases List.mem_cons.1 hr with rfl | hr
      · simpa only [Holds, inner_Y34, neg_le_neg_iff] using h1
      rcases List.mem_cons.1 hr with rfl | hr
      · simpa only [Holds, inner_Y34, neg_le_neg_iff] using h2
      · exact hE r hr
    have cB : ⟪x 5, x 3 - x 4⟫ ≤ ⟪x 6, x 3 - x 4⟫ → ⟪x 2, x 3 - x 4⟫ ≤ ⟪x 0, x 3 - x 4⟫ → False := fun h1 h2 => by
      refine iB fun r hr => ?_
      rcases List.mem_cons.1 hr with rfl | hr
      · simpa only [Holds, inner_Y34, neg_le_neg_iff] using h1
      rcases List.mem_cons.1 hr with rfl | hr
      · simpa only [Holds, inner_Y34, neg_le_neg_iff] using h2
      · exact hE r hr
    rcases lt_trichotomy (⟪x 5, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫) 0 with h | h | h
    · exact cB (by linarith) (E2 h)
    · by_cases h0 : ⟪x 0, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫
      · exact cA (by linarith) h0
      · exact cB (by linarith) (by by_contra h2; exact E3 h ⟨not_le.1 h0, not_le.1 h2⟩)
    · exact cA (by linarith) (E1 h)
  | rim hm cyc hc U D hcyc v I hU hD _ ih =>
    intro hE
    obtain ⟨B, b', c', d', h1, h2, h3, h4, hr⟩ := rim_mode N hN L hm hc hcyc hU hD
    refine ih B b' c' d' h1 h2 h3 h4 fun r hr' => ?_
    rcases List.mem_append.1 hr' with h | h
    exacts [hr r h, hE r h]

/-- The shape of the solid has a certificate tree. -/
def CertN (N : NF29 x) : Prop :=
  Cert (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t []

theorem certN_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (C : CertN N) : False :=
  cert_sound N hN ha2 hb0 hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ C (by simp)

/-- The certificates of the twelve quadrilateral rims are trees with one leaf. -/
theorem certN_of_rimCert12 (N : NF29 x) (R : RimCert12 N) : CertN N :=
  .leaf (RimCertE_of_RimCertL12 _ R)

theorem get_exA : List.get [((5, 6), v34), ((5, 0), v34)] = exA := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem get_exB : List.get [((6, 5), v34), ((0, 2), v34)] = exB := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The certificates of `RimCertX` (one in each case of the exchange) are trees with one node and two leaves. -/
theorem certN_of_rimCertX (N : NF29 x) (R : RimCertX (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t) : CertN N :=
  .exch R.ha R.hM (.leaf (by rw [get_exA]; exact R.hA)) (.leaf (by rw [get_exB]; exact R.hB))

/-- The open statement `StageGOpen29P` with the extra hypothesis that the shape has no certificate tree, in place of `¬ RimCert12 N`
(which it implies, `certN_of_rimCert12`), outside the explicit region of the exchange lemma, and outside `Edge34.Region34N` and `Edge34.Region34BN`. -/
def StageGOpen29Q : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertN N → ¬ Exchange.RegionExchN N → ¬ Edge34.Region34N N →
        ¬ Edge34.Region34BN N → False

theorem stageGOpen29P_of_Q (hQ : StageGOpen29Q) : StageGOpen29P := by
  intro x N hI hS hA hW hC hT ht ha hR hE _
  have hD := hS.1.1.stageGDomain
  by_cases hY : CertN N
  · exact certN_false N hI hD.ha2 hD.hb0 hD.hOB hY
  by_cases hZ : Exchange.RegionExchN N
  · obtain ⟨w, hw⟩ := hZ
    have E := Exchange.exchange N hI hD.hOB (by linarith [hw.ha]) (by linarith [hw.hM])
    exact Exchange.region_false N hI hD.hOB hD.hb0 ⟨E.1, E.2.1, E.2.2⟩ ⟨w, hw⟩
  by_cases h34 : Edge34.Region34N N
  · exact Edge34.region34_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) h34
  by_cases h34B : Edge34.Region34BN N
  · exact Edge34.region34B_false N hI hD.ha2 hD.hb0 hD.hOB h34B
  · exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B

end Minimality.H29.CertTree
