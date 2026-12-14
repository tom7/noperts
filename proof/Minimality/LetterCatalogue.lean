module

public import Minimality.LetterRuleAB

@[expose] public section

namespace Minimality.LetterCatalogue

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.Apex0Letters Minimality.LetterRuleAB

theorem alt4_sgn {ca cb cc cd A B C D E G : ℝ} (hA : A < 0) (hB : B < 0) (hC : C < 0) (hD : D < 0)
    (hE : E < 0) (hG : G < 0) (e1 : cc * A + cd * B = 0) (e2 : ca * C + cd * D = 0)
    (e3 : ca * E + cb * G = 0) (hcd : cd < 0) : 0 < ca ∧ cb < 0 ∧ 0 < cc := by
  have hc : 0 < cc := by
    by_contra h; push Not at h
    nlinarith [mul_pos_of_neg_of_neg hcd hB, mul_nonneg_of_nonpos_of_nonpos h hA.le]
  have ha : 0 < ca := by
    by_contra h; push Not at h
    nlinarith [mul_pos_of_neg_of_neg hcd hD, mul_nonneg_of_nonpos_of_nonpos h hC.le]
  refine ⟨ha, ?_, hc⟩
  by_contra h; push Not at h
  nlinarith [mul_neg_of_pos_of_neg ha hE, mul_nonpos_of_nonneg_of_nonpos h hG.le]

/-- **LEMMA-NO-4-ALT** (Carbon A432), vector form.  `u, v, w` are the edge directions `q - p, r - p, s - p`:
`Na, Nb` vanish on `u`, `Nb, Nc` on `v`, `Nc, Nd` on `w`, and the other two normals are negative there. -/
theorem exists_alt4 {Na Nb Nc Nd u v w : ℝ³}
    (hqa : ⟪Na, u⟫ = 0) (hqb : ⟪Nb, u⟫ = 0) (hqc : ⟪Nc, u⟫ < 0) (hqd : ⟪Nd, u⟫ < 0)
    (hrb : ⟪Nb, v⟫ = 0) (hrc : ⟪Nc, v⟫ = 0) (hra : ⟪Na, v⟫ < 0) (hrd : ⟪Nd, v⟫ < 0)
    (hsc : ⟪Nc, w⟫ = 0) (hsd : ⟪Nd, w⟫ = 0) (hsa : ⟪Na, w⟫ < 0) (hsb : ⟪Nb, w⟫ < 0) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ α • Na + γ • Nc = β • Nb + δ • Nd := by
  have hli : ¬ LinearIndependent ℝ ![Na, Nb, Nc, Nd] := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hg : g 0 • Na + g 1 • Nb + g 2 • Nc + g 3 • Nd = 0 := by simpa [Fin.sum_univ_four] using hg
  set ca := g 0; set cb := g 1; set cc := g 2; set cd := g 3
  have key : ∀ z : ℝ³, ca * ⟪Na, z⟫ + cb * ⟪Nb, z⟫ + cc * ⟪Nc, z⟫ + cd * ⟪Nd, z⟫ = 0 := by
    intro z
    have := congrArg (fun y => ⟪y, z⟫) hg
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at this
    linarith
  have e1 := key u; have e2 := key v; have e3 := key w
  rw [hqa, hqb] at e1; rw [hrb, hrc] at e2; rw [hsc, hsd] at e3
  have e1' : cc * ⟪Nc, u⟫ + cd * ⟪Nd, u⟫ = 0 := by linarith
  have e2' : ca * ⟪Na, v⟫ + cd * ⟪Nd, v⟫ = 0 := by linarith
  have e3' : ca * ⟪Na, w⟫ + cb * ⟪Nb, w⟫ = 0 := by linarith
  rcases lt_trichotomy cd 0 with hcd | hcd | hcd
  · obtain ⟨ha, hb, hc⟩ := alt4_sgn hqc hqd hra hrd hsa hsb e1' e2' e3' hcd
    refine ⟨ca, -cb, cc, -cd, ha, by linarith, hc, by linarith, ?_⟩
    rw [← sub_eq_zero, ← hg]; module
  · exfalso
    rw [hcd] at e1' e2'
    have hcc : cc = 0 := by
      have : cc * ⟪Nc, u⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hqc.ne
    have hca : ca = 0 := by
      have : ca * ⟪Na, v⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hra.ne
    have hcb : cb = 0 := by
      rw [hca] at e3'
      have : cb * ⟪Nb, w⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hsb.ne
    apply hi
    fin_cases i
    · exact hca
    · exact hcb
    · exact hcc
    · exact hcd
  · obtain ⟨ha, hb, hc⟩ := alt4_sgn (A := ⟪Nc, u⟫) (B := ⟪Nd, u⟫) (C := ⟪Na, v⟫) (D := ⟪Nd, v⟫)
      (E := ⟪Na, w⟫) (G := ⟪Nb, w⟫) hqc hqd hra hrd hsa hsb (cc := -cc) (cd := -cd) (ca := -ca)
      (cb := -cb) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨-ca, cb, -cc, cd, by linarith, by linarith, by linarith, hcd, ?_⟩
    have h2 : (-ca) • Na + (-cc) • Nc - (cb • Nb + cd • Nd) = -(ca • Na + cb • Nb + cc • Nc + cd • Nd) := by
      module
    rw [hg, neg_zero] at h2; exact sub_eq_zero.1 h2

/-! ### Generic: Rule C (`¬FacetCellF`) and the four-alternation lemma at a facet -/

section generic
variable {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

theorem inner_in_facet (F : S0xFac m S x) {t : Fin m} {p q : Fin n} (hp : p ∈ S t) (hq : q ∈ S t) :
    ⟪F.N t, x q - x p⟫ = 0 := by
  rw [F.inner_sub, F.zero t q hq, F.zero t p hp]; simp

theorem inner_off_facet (F : S0xFac m S x) {t : Fin m} {p q : Fin n} (hp : p ∈ S t) (hq : q ∉ S t) :
    ⟪F.N t, x q - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp]; have := F.neg t q hq; linarith

/-- **LEMMA-NO-4-ALT** on a facet family: four facets `a b c d` through a vertex `p`, with edges `p-q` in
`a ∩ b`, `p-r` in `b ∩ c`, `p-s` in `c ∩ d` (and `q, r, s` off the other two facets of the quadruple). -/
theorem exists_alt4_fac (F : S0xFac m S x) {a b c d : Fin m} {p q r s : Fin n}
    (hpa : p ∈ S a) (hpb : p ∈ S b) (hpc : p ∈ S c) (hpd : p ∈ S d)
    (hqa : q ∈ S a) (hqb : q ∈ S b) (hqc : q ∉ S c) (hqd : q ∉ S d)
    (hrb : r ∈ S b) (hrc : r ∈ S c) (hra : r ∉ S a) (hrd : r ∉ S d)
    (hsc : s ∈ S c) (hsd : s ∈ S d) (hsa : s ∉ S a) (hsb : s ∉ S b) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ α • F.N a + γ • F.N c = β • F.N b + δ • F.N d :=
  exists_alt4 (inner_in_facet F hpa hqa) (inner_in_facet F hpb hqb) (inner_off_facet F hpc hqc)
    (inner_off_facet F hpd hqd) (inner_in_facet F hpb hrb) (inner_in_facet F hpc hrc)
    (inner_off_facet F hpa hra) (inner_off_facet F hpd hrd) (inner_in_facet F hpc hsc)
    (inner_in_facet F hpd hsd) (inner_off_facet F hpa hsa) (inner_off_facet F hpb hsb)

theorem alt4_real {α β γ δ na nb nc nd : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h : α * na + γ * nc = β * nb + δ * nd) :
    ¬ (0 ≤ na ∧ 0 ≤ nc ∧ nb ≤ 0 ∧ nd ≤ 0 ∧ (0 < na ∨ 0 < nc ∨ nb < 0 ∨ nd < 0)) ∧
    ¬ (na ≤ 0 ∧ nc ≤ 0 ∧ 0 ≤ nb ∧ 0 ≤ nd ∧ (na < 0 ∨ nc < 0 ∨ 0 < nb ∨ 0 < nd)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5 | h5 | h5 | h5⟩
    · nlinarith [mul_pos hα h5, mul_nonneg hγ.le h2, mul_nonneg hβ.le (neg_nonneg.2 h3),
        mul_nonneg hδ.le (neg_nonneg.2 h4)]
    · nlinarith [mul_pos hγ h5, mul_nonneg hα.le h1, mul_nonneg hβ.le (neg_nonneg.2 h3),
        mul_nonneg hδ.le (neg_nonneg.2 h4)]
    · nlinarith [mul_pos hβ (neg_pos.2 h5), mul_nonneg hα.le h1, mul_nonneg hγ.le h2,
        mul_nonneg hδ.le (neg_nonneg.2 h4)]
    · nlinarith [mul_pos hδ (neg_pos.2 h5), mul_nonneg hα.le h1, mul_nonneg hγ.le h2,
        mul_nonneg hβ.le (neg_nonneg.2 h3)]
  · rintro ⟨h1, h2, h3, h4, h5 | h5 | h5 | h5⟩
    · nlinarith [mul_pos hα (neg_pos.2 h5), mul_nonneg hγ.le (neg_nonneg.2 h2), mul_nonneg hβ.le h3,
        mul_nonneg hδ.le h4]
    · nlinarith [mul_pos hγ (neg_pos.2 h5), mul_nonneg hα.le (neg_nonneg.2 h1), mul_nonneg hβ.le h3,
        mul_nonneg hδ.le h4]
    · nlinarith [mul_pos hβ h5, mul_nonneg hα.le (neg_nonneg.2 h1), mul_nonneg hγ.le (neg_nonneg.2 h2),
        mul_nonneg hδ.le h4]
    · nlinarith [mul_pos hδ h5, mul_nonneg hα.le (neg_nonneg.2 h1), mul_nonneg hγ.le (neg_nonneg.2 h2),
        mul_nonneg hβ.le h3]

/-- **Corollary** of LEMMA-NO-4-ALT: for no view `y` do the four facets alternate in sign (weakly, with one
strict). -/
theorem no_alt4_view (F : S0xFac m S x) {a b c d : Fin m} {p q r s : Fin n}
    (hpa : p ∈ S a) (hpb : p ∈ S b) (hpc : p ∈ S c) (hpd : p ∈ S d)
    (hqa : q ∈ S a) (hqb : q ∈ S b) (hqc : q ∉ S c) (hqd : q ∉ S d)
    (hrb : r ∈ S b) (hrc : r ∈ S c) (hra : r ∉ S a) (hrd : r ∉ S d)
    (hsc : s ∈ S c) (hsd : s ∈ S d) (hsa : s ∉ S a) (hsb : s ∉ S b) (y : ℝ³) :
    ¬ (0 ≤ ⟪F.N a, y⟫ ∧ 0 ≤ ⟪F.N c, y⟫ ∧ ⟪F.N b, y⟫ ≤ 0 ∧ ⟪F.N d, y⟫ ≤ 0 ∧
      (0 < ⟪F.N a, y⟫ ∨ 0 < ⟪F.N c, y⟫ ∨ ⟪F.N b, y⟫ < 0 ∨ ⟪F.N d, y⟫ < 0)) ∧
    ¬ (⟪F.N a, y⟫ ≤ 0 ∧ ⟪F.N c, y⟫ ≤ 0 ∧ 0 ≤ ⟪F.N b, y⟫ ∧ 0 ≤ ⟪F.N d, y⟫ ∧
      (⟪F.N a, y⟫ < 0 ∨ ⟪F.N c, y⟫ < 0 ∨ 0 < ⟪F.N b, y⟫ ∨ 0 < ⟪F.N d, y⟫)) := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h⟩ :=
    exists_alt4_fac F hpa hpb hpc hpd hqa hqb hqc hqd hrb hrc hra hrd hsc hsd hsa hsb
  refine alt4_real hα hβ hγ hδ ?_
  have := congrArg (fun z => ⟪z, y⟫) h
  simpa only [inner_add_left, real_inner_smul_left] using this

end generic

/-! ### The type-24 instance -/

/-- The membership pattern of four consecutive facets `a b c d` at a vertex `p` of `s0x_S24`. -/
def Alt4Mem (a b c d : Fin 9) (p q r s : Fin 7) : Prop :=
  p ∈ s0x_S24 a ∧ p ∈ s0x_S24 b ∧ p ∈ s0x_S24 c ∧ p ∈ s0x_S24 d ∧
  q ∈ s0x_S24 a ∧ q ∈ s0x_S24 b ∧ q ∉ s0x_S24 c ∧ q ∉ s0x_S24 d ∧
  r ∈ s0x_S24 b ∧ r ∈ s0x_S24 c ∧ r ∉ s0x_S24 a ∧ r ∉ s0x_S24 d ∧
  s ∈ s0x_S24 c ∧ s ∈ s0x_S24 d ∧ s ∉ s0x_S24 a ∧ s ∉ s0x_S24 b

instance (a b c d : Fin 9) (p q r s : Fin 7) : Decidable (Alt4Mem a b c d p q r s) := by
  unfold Alt4Mem; infer_instance

theorem cdot_eq_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b c : Fin 7) :
    cdot F t a b c = ⟪F.N t, -footVec (x a) (x b) (x c)⟫ := by
  unfold cdot; rw [inner_neg_right]

/-- LEMMA-NO-4-ALT in the Carbon sign: at the view of the letter `(A, B, C)`, no four consecutive facets
alternate in sign of `N_t . m`. -/
theorem cd_alt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a b c d : Fin 9} {p q r s : Fin 7}
    (hm : Alt4Mem a b c d p q r s) (A B C : Fin 7) :
    ¬ (0 ≤ cdot F a A B C ∧ 0 ≤ cdot F c A B C ∧ cdot F b A B C ≤ 0 ∧ cdot F d A B C ≤ 0 ∧
      (0 < cdot F a A B C ∨ 0 < cdot F c A B C ∨ cdot F b A B C < 0 ∨ cdot F d A B C < 0)) ∧
    ¬ (cdot F a A B C ≤ 0 ∧ cdot F c A B C ≤ 0 ∧ 0 ≤ cdot F b A B C ∧ 0 ≤ cdot F d A B C ∧
      (cdot F a A B C < 0 ∨ cdot F c A B C < 0 ∨ 0 < cdot F b A B C ∨ 0 < cdot F d A B C)) := by
  obtain ⟨hpa, hpb, hpc, hpd, hqa, hqb, hqc, hqd, hrb, hrc, hra, hrd, hsc, hsd, hsa, hsb⟩ := hm
  simp only [cdot_eq_inner]
  exact no_alt4_view F hpa hpb hpc hpd hqa hqb hqc hqd hrb hrc hra hrd hsc hsd hsa hsb _

/-- **Rule C** (from `¬FacetCellF`): a facet `g` facing the view (`cdot g < 0`) whose neighbours `nb g` all
face away (`cdot s > 0`), except those in `Z` which may be edge-on (`cdot s >= 0`; `Z` has a common vertex
`i` and a vertex `j` off all of `Z`, to perturb), is impossible. -/
theorem rcC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) {A B C : Fin 7} {g : Fin 9}
    {Z : Finset (Fin 9)} {i j : Fin 7} (hZ : ∀ s ∈ Z, i ∈ s0x_S24 s ∧ j ∉ s0x_S24 s)
    (hg : cdot F g A B C < 0)
    (hnb : ∀ s ∈ Minimality.T24.Z0.nb g, 0 < cdot F s A B C ∨ (s ∈ Z ∧ 0 ≤ cdot F s A B C)) : False := by
  refine facetCell_pert' F hFC g (footVec (x A) (x B) (x C)) (x j - x i) (Or.inl (by unfold cdot at hg; linarith)) ?_
  intro s hs
  rcases hnb s hs with h | ⟨hsZ, h⟩
  · exact Or.inl (by unfold cdot at h; linarith)
  · refine Or.inr ⟨by unfold cdot at h; linarith, ?_⟩
    obtain ⟨hi, hj⟩ := hZ s hsZ
    rw [F.inner_sub, F.zero s i hi]; have := F.neg s j hj; linarith

theorem cat_f7_362 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 3) (x 6) (x 2)) (h1 : footLam (x 3) (x 6) (x 2) < 1)
    (d04 : ⟪x 0, footVec (x 3) (x 6) (x 2)⟫ ≠ ⟪x 4, footVec (x 3) (x 6) (x 2)⟫)
    (d06 : ⟪x 0, footVec (x 3) (x 6) (x 2)⟫ ≠ ⟪x 6, footVec (x 3) (x 6) (x 2)⟫)
    (d46 : ⟪x 4, footVec (x 3) (x 6) (x 2)⟫ ≠ ⟪x 6, footVec (x 3) (x 6) (x 2)⟫)
    (hlc : ¬ LCRows F 7 3 6 2) :
    cdot F 3 3 6 2 ≤ 0 ∨ (cdot F 4 3 6 2 ≤ 0 ∧ cdot F 1 3 6 2 ≤ 0) := by
  have hf : cdot F 7 3 6 2 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 7) (p := 3) (q := 2) (by decide) (by decide))
      (kfacet_perp F (f := 7) (p := 6) (q := 2) (by decide) (by decide))]
    simp
  have hg : cdot F 8 3 6 2 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi0 : 0 < cdot F 0 3 6 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi2 : 0 < cdot F 2 3 6 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 3 6 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi6 : 0 < cdot F 6 3 6 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 8 3 6 2 < 0 → 0 ≤ cdot F 3 3 6 2 → 0 < cdot F 4 3 6 2 → 0 ≤ cdot F 7 3 6 2 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 8) (Z := {7, 3}) (i := 3) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({3, 4, 7} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inr ⟨by decide, k2⟩
  have rc1 : cdot F 8 3 6 2 < 0 → 0 < cdot F 3 3 6 2 → 0 ≤ cdot F 4 3 6 2 → 0 ≤ cdot F 7 3 6 2 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 8) (Z := {7, 4}) (i := 6) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({3, 4, 7} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  have rb0 : 0 ≤ cdot F 4 3 6 2 ∨ ∃ t ∈ ({1, 3} : Finset (Fin 9)), cdot F t 3 6 2 ≤ 0 := by
    rcases ruleB_ex F (f := 7) (g := 8) (t1 := 4) (a := 3) (b := 6) (c := 2) (e := 4)
      (p := 0) (q := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {1, 3}) (by decide) h0 h1 (Ne.symm d06) (Ne.symm d46) d04 hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

theorem cat_f7_236 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 3) (x 6)) (h1 : footLam (x 2) (x 3) (x 6) < 1)
    (d03 : ⟪x 0, footVec (x 2) (x 3) (x 6)⟫ ≠ ⟪x 3, footVec (x 2) (x 3) (x 6)⟫)
    (d05 : ⟪x 0, footVec (x 2) (x 3) (x 6)⟫ ≠ ⟪x 5, footVec (x 2) (x 3) (x 6)⟫)
    (d35 : ⟪x 3, footVec (x 2) (x 3) (x 6)⟫ ≠ ⟪x 5, footVec (x 2) (x 3) (x 6)⟫)
    (hlc : ¬ LCRows F 7 2 3 6) :
    cdot F 3 2 3 6 ≤ 0 ∨ (cdot F 2 2 3 6 ≤ 0 ∧ cdot F 0 2 3 6 ≤ 0) := by
  have hf : cdot F 7 2 3 6 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 7) (p := 2) (q := 6) (by decide) (by decide))
      (kfacet_perp F (f := 7) (p := 3) (q := 6) (by decide) (by decide))]
    simp
  have hg : cdot F 6 2 3 6 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi1 : 0 < cdot F 1 2 3 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi4 : 0 < cdot F 4 2 3 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 2 3 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi8 : 0 < cdot F 8 2 3 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 6 2 3 6 < 0 → 0 ≤ cdot F 7 2 3 6 → 0 ≤ cdot F 3 2 3 6 → 0 < cdot F 2 2 3 6 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 6) (Z := {7, 3}) (i := 3) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({7, 3, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inl k2
  have rc1 : cdot F 6 2 3 6 < 0 → 0 ≤ cdot F 7 2 3 6 → 0 < cdot F 3 2 3 6 → 0 ≤ cdot F 2 2 3 6 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 6) (Z := {7, 2}) (i := 2) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({7, 3, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inr ⟨by decide, k2⟩
  have rb0 : 0 ≤ cdot F 2 2 3 6 ∨ ∃ t ∈ ({0, 3} : Finset (Fin 9)), cdot F t 2 3 6 ≤ 0 := by
    rcases ruleB_ex F (f := 7) (g := 6) (t1 := 2) (a := 2) (b := 3) (c := 6) (e := 5)
      (p := 5) (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {0, 3}) (by decide) h0 h1 d35 (Ne.symm d03) (Ne.symm d05) hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

theorem cat_f7_263 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 6) (x 3)) (h1 : footLam (x 2) (x 6) (x 3) < 1)
    (d01 : ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 1, footVec (x 2) (x 6) (x 3)⟫)
    (d06 : ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 6, footVec (x 2) (x 6) (x 3)⟫)
    (d16 : ⟪x 1, footVec (x 2) (x 6) (x 3)⟫ ≠ ⟪x 6, footVec (x 2) (x 6) (x 3)⟫)
    (hlc : ¬ LCRows F 7 2 6 3) :
    (cdot F 0 2 6 3 ≤ 0 ∧ (cdot F 1 2 6 3 ≤ 0 ∨ cdot F 2 2 6 3 ≤ 0)) ∨ (cdot F 1 2 6 3 ≤ 0 ∧ (cdot F 0 2 6 3 ≤ 0 ∨ cdot F 4 2 6 3 ≤ 0)) := by
  have hf : cdot F 7 2 6 3 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 7) (p := 2) (q := 3) (by decide) (by decide))
      (kfacet_perp F (f := 7) (p := 6) (q := 3) (by decide) (by decide))]
    simp
  have hg : cdot F 5 2 6 3 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 2 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi6 : 0 < cdot F 6 2 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi8 : 0 < cdot F 8 2 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 5 2 6 3 < 0 → 0 ≤ cdot F 0 2 6 3 → 0 ≤ cdot F 7 2 6 3 → 0 < cdot F 1 2 6 3 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 5) (Z := {7, 0}) (i := 2) (j := 4) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({0, 7, 1} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inl k2
  have rc1 : cdot F 5 2 6 3 < 0 → 0 < cdot F 0 2 6 3 → 0 ≤ cdot F 7 2 6 3 → 0 ≤ cdot F 1 2 6 3 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 5) (Z := {7, 1}) (i := 6) (j := 4) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({0, 7, 1} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  have rb0 : 0 ≤ cdot F 0 2 6 3 ∨ ∃ t ∈ ({1, 2, 4} : Finset (Fin 9)), cdot F t 2 6 3 ≤ 0 := by
    rcases ruleB_ex F (f := 7) (g := 5) (t1 := 0) (a := 2) (b := 6) (c := 3) (e := 1)
      (p := 1) (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {1, 2, 4}) (by decide) h0 h1 (Ne.symm d16) (Ne.symm d06) (Ne.symm d01) hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  have rb1 : 0 ≤ cdot F 1 2 6 3 ∨ ∃ t ∈ ({0, 2, 4} : Finset (Fin 9)), cdot F t 2 6 3 ≤ 0 := by
    rcases ruleB_ex F (f := 7) (g := 5) (t1 := 1) (a := 2) (b := 6) (c := 3) (e := 1)
      (p := 0) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {0, 2, 4}) (by decide) h0 h1 (Ne.symm d06) (Ne.symm d16) d01 hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  obtain ⟨ka0, kb0⟩ := cd_alt F (a := 2) (b := 0) (c := 1) (d := 4) (p := 0) (q := 2) (r := 1) (s := 6) (by decide) 2 6 3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0 rb1
  grind

theorem cat_f8_463 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1)
    (d01 : ⟪x 0, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 3)⟫)
    (d06 : ⟪x 0, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 6, footVec (x 4) (x 6) (x 3)⟫)
    (d16 : ⟪x 1, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 6, footVec (x 4) (x 6) (x 3)⟫)
    (hlc : ¬ LCRows F 8 4 6 3) :
    cdot F 1 4 6 3 ≤ 0 ∧ (cdot F 0 4 6 3 ≤ 0 ∨ cdot F 5 4 6 3 ≤ 0) := by
  have hf : cdot F 8 4 6 3 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 8) (p := 4) (q := 3) (by decide) (by decide))
      (kfacet_perp F (f := 8) (p := 6) (q := 3) (by decide) (by decide))]
    simp
  have hg : cdot F 4 4 6 3 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 4 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi6 : 0 < cdot F 6 4 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 4 6 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 4 4 6 3 < 0 → 0 < cdot F 3 4 6 3 → 0 ≤ cdot F 8 4 6 3 → 0 ≤ cdot F 1 4 6 3 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 4) (Z := {8, 1}) (i := 6) (j := 2) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({3, 8, 1} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  have rb0 : 0 ≤ cdot F 1 4 6 3 ∨ ∃ t ∈ ({0, 2, 5} : Finset (Fin 9)), cdot F t 4 6 3 ≤ 0 := by
    rcases ruleB_ex F (f := 8) (g := 4) (t1 := 1) (a := 4) (b := 6) (c := 3) (e := 0)
      (p := 1) (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {0, 2, 5}) (by decide) h0 h1 (Ne.symm d16) (Ne.symm d06) (Ne.symm d01) hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  obtain ⟨ka0, kb0⟩ := cd_alt F (a := 0) (b := 2) (c := 3) (d := 4) (p := 0) (q := 2) (r := 5) (s := 4) (by decide) 4 6 3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

theorem cat_f6_253 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 3)) (h1 : footLam (x 2) (x 5) (x 3) < 1)
    (d01 : ⟪x 0, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 2) (x 5) (x 3)⟫)
    (d05 : ⟪x 0, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 5) (x 3)⟫)
    (d15 : ⟪x 1, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 5, footVec (x 2) (x 5) (x 3)⟫)
    (hlc : ¬ LCRows F 6 2 5 3) :
    cdot F 0 2 5 3 ≤ 0 ∧ (cdot F 1 2 5 3 ≤ 0 ∨ cdot F 5 2 5 3 ≤ 0) := by
  have hf : cdot F 6 2 5 3 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 6) (p := 2) (q := 3) (by decide) (by decide))
      (kfacet_perp F (f := 6) (p := 5) (q := 3) (by decide) (by decide))]
    simp
  have hg : cdot F 2 2 5 3 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 2 5 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 2 5 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi8 : 0 < cdot F 8 2 5 3 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 2 2 5 3 < 0 → 0 ≤ cdot F 0 2 5 3 → 0 ≤ cdot F 6 2 5 3 → 0 < cdot F 3 2 5 3 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 2) (Z := {6, 0}) (i := 2) (j := 4) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({0, 6, 3} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inl k2
  have rb0 : 0 ≤ cdot F 0 2 5 3 ∨ ∃ t ∈ ({1, 4, 5} : Finset (Fin 9)), cdot F t 2 5 3 ≤ 0 := by
    rcases ruleB_ex F (f := 6) (g := 2) (t1 := 0) (a := 2) (b := 5) (c := 3) (e := 0)
      (p := 0) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Fr := {1, 4, 5}) (by decide) h0 h1 (Ne.symm d05) (Ne.symm d15) d01 hlc with h | ⟨t, ht, hp⟩
    · exact Or.inl ((cdot_nonneg_iff F).2 h)
    · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩
  obtain ⟨ka0, kb0⟩ := cd_alt F (a := 0) (b := 1) (c := 4) (d := 3) (p := 0) (q := 1) (r := 6) (s := 4) (by decide) 2 5 3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

theorem cat_f2_052 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 0) (x 5) (x 2)) (h1 : footLam (x 0) (x 5) (x 2) < 1) :
    cdot F 4 0 5 2 ≤ 0 ∨ cdot F 8 0 5 2 ≤ 0 := by
  have hf : cdot F 2 0 5 2 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 2) (p := 0) (q := 2) (by decide) (by decide))
      (kfacet_perp F (f := 2) (p := 5) (q := 2) (by decide) (by decide))]
    simp
  have hg : cdot F 3 0 5 2 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi0 : 0 < cdot F 0 0 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 0 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi6 : 0 < cdot F 6 0 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 0 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 3 0 5 2 < 0 → 0 ≤ cdot F 4 0 5 2 → 0 < cdot F 8 0 5 2 → 0 < cdot F 6 0 5 2 → 0 ≤ cdot F 2 0 5 2 → False := by
    intro hg' k0 k1 k2 k3
    refine rcC F hFC (g := 3) (Z := {2, 4}) (i := 0) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({4, 8, 6, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inl k2
    · exact Or.inr ⟨by decide, k3⟩
  grind

theorem cat_f6_352 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 3) (x 5) (x 2)) (h1 : footLam (x 3) (x 5) (x 2) < 1) :
    cdot F 4 3 5 2 ≤ 0 ∨ cdot F 8 3 5 2 ≤ 0 := by
  have hf : cdot F 6 3 5 2 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 6) (p := 3) (q := 2) (by decide) (by decide))
      (kfacet_perp F (f := 6) (p := 5) (q := 2) (by decide) (by decide))]
    simp
  have hg : cdot F 3 3 5 2 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi0 : 0 < cdot F 0 3 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi2 : 0 < cdot F 2 3 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 3 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 3 5 2 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 3 3 5 2 < 0 → 0 < cdot F 4 3 5 2 → 0 ≤ cdot F 8 3 5 2 → 0 ≤ cdot F 6 3 5 2 → 0 < cdot F 2 3 5 2 → False := by
    intro hg' k0 k1 k2 k3
    refine rcC F hFC (g := 3) (Z := {6, 8}) (i := 3) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({4, 8, 6, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
    · exact Or.inl k3
  grind

theorem cat_f4_046 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1) :
    cdot F 2 0 4 6 ≤ 0 ∨ cdot F 6 0 4 6 ≤ 0 := by
  have hf : cdot F 4 0 4 6 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 4) (p := 0) (q := 6) (by decide) (by decide))
      (kfacet_perp F (f := 4) (p := 4) (q := 6) (by decide) (by decide))]
    simp
  have hg : cdot F 3 0 4 6 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi1 : 0 < cdot F 1 0 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 0 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 0 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi8 : 0 < cdot F 8 0 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 3 0 4 6 < 0 → 0 ≤ cdot F 4 0 4 6 → 0 < cdot F 8 0 4 6 → 0 < cdot F 6 0 4 6 → 0 ≤ cdot F 2 0 4 6 → False := by
    intro hg' k0 k1 k2 k3
    refine rcC F hFC (g := 3) (Z := {4, 2}) (i := 0) (j := 1) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({4, 8, 6, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inl k2
    · exact Or.inr ⟨by decide, k3⟩
  grind

theorem cat_f8_346 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 3) (x 4) (x 6)) (h1 : footLam (x 3) (x 4) (x 6) < 1) :
    cdot F 2 3 4 6 ≤ 0 ∨ cdot F 6 3 4 6 ≤ 0 := by
  have hf : cdot F 8 3 4 6 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 8) (p := 3) (q := 6) (by decide) (by decide))
      (kfacet_perp F (f := 8) (p := 4) (q := 6) (by decide) (by decide))]
    simp
  have hg : cdot F 3 3 4 6 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi1 : 0 < cdot F 1 3 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi4 : 0 < cdot F 4 3 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi5 : 0 < cdot F 5 3 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi7 : 0 < cdot F 7 3 4 6 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 3 3 4 6 < 0 → 0 < cdot F 4 3 4 6 → 0 ≤ cdot F 8 3 4 6 → 0 ≤ cdot F 6 3 4 6 → 0 < cdot F 2 3 4 6 → False := by
    intro hg' k0 k1 k2 k3
    refine rcC F hFC (g := 3) (Z := {8, 6}) (i := 3) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({4, 8, 6, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
    · exact Or.inl k3
  grind

theorem cat_f4_064 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 0) (x 6) (x 4)) (h1 : footLam (x 0) (x 6) (x 4) < 1) :
    cdot F 0 0 6 4 ≤ 0 ∨ cdot F 5 0 6 4 ≤ 0 := by
  have hf : cdot F 4 0 6 4 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 4) (p := 0) (q := 4) (by decide) (by decide))
      (kfacet_perp F (f := 4) (p := 6) (q := 4) (by decide) (by decide))]
    simp
  have hg : cdot F 1 0 6 4 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 0 6 4 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi8 : 0 < cdot F 8 0 6 4 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 1 0 6 4 < 0 → 0 ≤ cdot F 0 0 6 4 → 0 < cdot F 5 0 6 4 → 0 ≤ cdot F 4 0 6 4 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 1) (Z := {4, 0}) (i := 0) (j := 3) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({0, 5, 4} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inr ⟨by decide, k2⟩
  have rc1 : cdot F 1 0 6 4 < 0 → 0 < cdot F 0 0 6 4 → 0 ≤ cdot F 5 0 6 4 → 0 ≤ cdot F 4 0 6 4 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 1) (Z := {4, 5}) (i := 6) (j := 3) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({0, 5, 4} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  grind

theorem cat_f2_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 0) (x 2) (x 5)) (h1 : footLam (x 0) (x 2) (x 5) < 1) :
    cdot F 1 0 2 5 ≤ 0 ∨ cdot F 5 0 2 5 ≤ 0 := by
  have hf : cdot F 2 0 2 5 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 2) (p := 0) (q := 5) (by decide) (by decide))
      (kfacet_perp F (f := 2) (p := 2) (q := 5) (by decide) (by decide))]
    simp
  have hg : cdot F 0 0 2 5 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 0 2 5 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi6 : 0 < cdot F 6 0 2 5 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 0 0 2 5 < 0 → 0 ≤ cdot F 1 0 2 5 → 0 < cdot F 5 0 2 5 → 0 ≤ cdot F 2 0 2 5 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 0) (Z := {2, 1}) (i := 0) (j := 3) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({1, 5, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inr ⟨by decide, k2⟩
  have rc1 : cdot F 0 0 2 5 < 0 → 0 < cdot F 1 0 2 5 → 0 ≤ cdot F 5 0 2 5 → 0 ≤ cdot F 2 0 2 5 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 0) (Z := {2, 5}) (i := 2) (j := 3) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({1, 5, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  grind

theorem cat_f8_364 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 3) (x 6) (x 4)) (h1 : footLam (x 3) (x 6) (x 4) < 1) :
    cdot F 5 3 6 4 ≤ 0 ∨ cdot F 6 3 6 4 ≤ 0 := by
  have hf : cdot F 8 3 6 4 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 8) (p := 3) (q := 4) (by decide) (by decide))
      (kfacet_perp F (f := 8) (p := 6) (q := 4) (by decide) (by decide))]
    simp
  have hg : cdot F 7 3 6 4 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi3 : 0 < cdot F 3 3 6 4 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi4 : 0 < cdot F 4 3 6 4 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 7 3 6 4 < 0 → 0 ≤ cdot F 6 3 6 4 → 0 ≤ cdot F 8 3 6 4 → 0 < cdot F 5 3 6 4 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 7) (Z := {8, 6}) (i := 3) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inl k2
  have rc1 : cdot F 7 3 6 4 < 0 → 0 < cdot F 6 3 6 4 → 0 ≤ cdot F 8 3 6 4 → 0 ≤ cdot F 5 3 6 4 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 7) (Z := {8, 5}) (i := 6) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inl k0
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inr ⟨by decide, k2⟩
  grind

theorem cat_f6_235 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 3) (x 5)) (h1 : footLam (x 2) (x 3) (x 5) < 1) :
    cdot F 5 2 3 5 ≤ 0 ∨ cdot F 8 2 3 5 ≤ 0 := by
  have hf : cdot F 6 2 3 5 = 0 := by
    unfold cdot
    rw [footVec_perp (kfacet_perp F (f := 6) (p := 2) (q := 5) (by decide) (by decide))
      (kfacet_perp F (f := 6) (p := 3) (q := 5) (by decide) (by decide))]
    simp
  have hg : cdot F 7 2 3 5 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi2 : 0 < cdot F 2 2 3 5 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have hi3 : 0 < cdot F 3 2 3 5 := cdot_pos_of_apex F h0 h1 (by decide) (by decide)
  have rc0 : cdot F 7 2 3 5 < 0 → 0 ≤ cdot F 6 2 3 5 → 0 ≤ cdot F 8 2 3 5 → 0 < cdot F 5 2 3 5 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 7) (Z := {6, 8}) (i := 3) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inr ⟨by decide, k1⟩
    · exact Or.inl k2
  have rc1 : cdot F 7 2 3 5 < 0 → 0 ≤ cdot F 6 2 3 5 → 0 < cdot F 8 2 3 5 → 0 ≤ cdot F 5 2 3 5 → False := by
    intro hg' k0 k1 k2
    refine rcC F hFC (g := 7) (Z := {6, 5}) (i := 2) (j := 0) (by decide) hg' ?_
    intro s hs
    have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k0⟩
    · exact Or.inl k1
    · exact Or.inr ⟨by decide, k2⟩
  grind

end Minimality.LetterCatalogue
