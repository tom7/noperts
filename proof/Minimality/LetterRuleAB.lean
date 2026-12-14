module

public import Minimality.Chord04Letters
public import Minimality.Apex0Letters

@[expose] public section

/-!
# LetterRuleAB: Carbon A431 "Rule A" / "Rule B" as generic type-24 lemmas (file sign)

View `m = footVec (x a) (x b) (x c)` (`= foot - apex`); Carbon's `m` is `-m`.  `cdot F t a b c := <N_t, -m>` is
Carbon's `N_t . m_c`.  For a triangle letter `f = {a,b,c}` with `0 < lam < 1`:
* (I)  `inner_foot_neg` (G11bT3Letter): facet `t` through `c`, not through both `a, b`: `<N_t, m> < 0` (Carbon `> 0`).
* (II) `inner_foot_pos`: facet `t` through `a, b` not `c`: `<N_t, m> > 0` (Carbon `< 0`).
(both already in the tree; restated with Carbon sign as `cdot_pos_of_apex`, `cdot_neg_of_chord`).
* `lcRows_ruleA`: every other facet (through neither `c` nor both `a, b`) has `<N_t,m> < 0` => `LCRows` (3-rim a,b,e of
  `f_opp = {a,b,e}`), extra: heights of `b`, `e` differ.
* `lcRows_ruleB`: the same with one free triangle `t1 = {x,y,w}` sharing an edge with `f_opp` and `<N_t1,m> > 0`:
  4-rim; extra: heights of `b, p, q` pairwise distinct.
-/

namespace Minimality.LetterRuleAB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.Apex0Letters

/-- Carbon's `N_t . m_c` (his `m = apex - foot = -footVec`). -/
noncomputable def cdot {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b c : Fin 7) : ℝ :=
  -⟪F.N t, footVec (x a) (x b) (x c)⟫

theorem cdot_le_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7} :
    cdot F t a b c ≤ 0 ↔ 0 ≤ ⟪F.N t, footVec (x a) (x b) (x c)⟫ := by
  unfold cdot; constructor <;> intro h <;> linarith

theorem cdot_nonneg_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7} :
    0 ≤ cdot F t a b c ↔ ⟪F.N t, footVec (x a) (x b) (x c)⟫ ≤ 0 := by
  unfold cdot; constructor <;> intro h <;> linarith

/-- (I), Carbon sign: facet through the apex `c`, not through both `a, b`: `N_t . m_c > 0`. -/
theorem cdot_pos_of_apex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7}
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (hc : c ∈ s0x_S24 t) (hab : a ∉ s0x_S24 t ∨ b ∉ s0x_S24 t) : 0 < cdot F t a b c := by
  unfold cdot; have := inner_foot_neg F h0 h1 hc hab; linarith

/-- (II), Carbon sign: facet through the chord `a, b`, not through `c`: `N_t . m_c < 0`. -/
theorem cdot_neg_of_chord {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 t) (hb : b ∈ s0x_S24 t) (hc : c ∉ s0x_S24 t) : cdot F t a b c < 0 := by
  unfold cdot; have := inner_foot_pos F ha hb hc; linarith

/-- The 3-rim `a, b, e` and 4-rim `a, b, p, q`. -/
def ruleRim3 (a b e : Fin 7) : ZMod 3 → Fin 7 := ![a, b, e]
def ruleRim4 (a b p q : Fin 7) : ZMod 4 → Fin 7 := ![a, b, p, q]

/-- two-point cyclic sequences with distinct values are unimodal. -/
theorem uni_two {z : ZMod 2 → ℝ} (hinj : Function.Injective z) : IsCyclicUnimodal z := by
  refine ⟨hinj, Finset.card_eq_one.mpr ?_⟩
  rcases lt_or_gt_of_ne (fun h : z 0 = z 1 => absurd (hinj h) (by decide)) with h01 | h10
  · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (1 - 1) < z 1 from h01, show z (1 + 1) < z 1 from h01⟩, ?_⟩⟩
    intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
    · exact absurd hi.2.1 (not_lt_of_gt h01)
    · rfl
  · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show z (0 - 1) < z 0 from h10, show z (0 + 1) < z 0 from h10⟩, ?_⟩⟩
    intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
    · rfl
    · exact absurd hi.2.1 (not_lt_of_gt h10)

/-- **Rule A** (file sign).  `f = {a,b,c}` triangle, `g = f_opp = {a,b,e}`; the 3-rim `a, b, e` is the silhouette
when every facet other than `f, g` through neither `c` nor both `a, b` faces away (`<N_t, m> < 0`).  The side
conditions are decidable facet combinatorics; the only metric extra is `z_b ≠ z_e` (rim heights tie `z_a = z_b`). -/
theorem lcRows_ruleA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g : Fin 9} {a b c e : Fin 7}
    (hfac : s0x_S24 f = {a, b, c}) (hgfac : s0x_S24 g = {a, b, e}) (hab : a ≠ b)
    (hcg : c ∉ s0x_S24 g)
    (hinj : Function.Injective (ruleRim3 a b e))
    (hnod : ∀ i : ZMod 3, (ruleRim3 a b e) i ≠ c)
    (hcyc : S0xCycUD s0x_S24 (ruleRim3 a b e) {g} (Finset.univ \ {g}))
    (hcomb : ∀ t, a ∈ s0x_S24 t → b ∈ s0x_S24 t → t = f ∨ t = g)
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (hfree : ∀ t, t ≠ f → t ≠ g → c ∉ s0x_S24 t → ⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0)
    (hz : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x e, footVec (x a) (x b) (x c)⟫) :
    LCRows F f a b c := by
  have hag : a ∈ s0x_S24 g := by rw [hgfac]; simp
  have hbg : b ∈ s0x_S24 g := by rw [hgfac]; simp
  refine lcRows_of_cyc F (g := g) hfac hab hag hbg hcg (N := 2) (by norm_num) hinj hcyc rfl rfl hnod
    ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact inner_foot_pos F hag hbg hcg
  · intro t ht htf
    have htg : t ≠ g := by simpa using ht
    by_cases hct : c ∈ s0x_S24 t
    · refine inner_foot_neg F h0 h1 hct ?_
      by_contra hn; push Not at hn
      rcases hcomb t hn.1 hn.2 with h | h
      · exact htf h
      · exact htg h
    · exact hfree t htf htg hct
  · have hs : (skipAt (fun i => ⟪x (ruleRim3 a b e i), footVec (x a) (x b) (x c)⟫) 0) 0 ≠
        (skipAt (fun i => ⟪x (ruleRim3 a b e i), footVec (x a) (x b) (x c)⟫) 0) 1 := hz
    refine uni_two ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hs | exact absurd hij.symm hs

/-- **Rule B** (file sign): as Rule A plus one free triangle `t1` sharing an edge with `g`, facing the viewer
(`<N_t1, m> > 0`); rim `a, b, p, q` (boundary of `g ∪ t1`).  Extra: heights of `b, p, q` pairwise distinct. -/
theorem lcRows_ruleB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g t1 : Fin 9} {a b c e p q : Fin 7}
    (hfac : s0x_S24 f = {a, b, c}) (hgfac : s0x_S24 g = {a, b, e}) (hab : a ≠ b)
    (hcg : c ∉ s0x_S24 g)
    (hinj : Function.Injective (ruleRim4 a b p q))
    (hnod : ∀ i : ZMod 4, (ruleRim4 a b p q) i ≠ c)
    (hcyc : S0xCycUD s0x_S24 (ruleRim4 a b p q) {g, t1} (Finset.univ \ {g, t1}))
    (hcomb : ∀ t, a ∈ s0x_S24 t → b ∈ s0x_S24 t → t = f ∨ t = g)
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (ht1 : 0 < ⟪F.N t1, footVec (x a) (x b) (x c)⟫)
    (hfree : ∀ t, t ≠ f → t ≠ g → t ≠ t1 → c ∉ s0x_S24 t → ⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0)
    (d1 : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x p, footVec (x a) (x b) (x c)⟫)
    (d2 : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x q, footVec (x a) (x b) (x c)⟫)
    (d3 : ⟪x p, footVec (x a) (x b) (x c)⟫ ≠ ⟪x q, footVec (x a) (x b) (x c)⟫) :
    LCRows F f a b c := by
  have hag : a ∈ s0x_S24 g := by rw [hgfac]; simp
  have hbg : b ∈ s0x_S24 g := by rw [hgfac]; simp
  refine lcRows_of_cyc F (g := g) hfac hab hag hbg hcg (N := 3) (by norm_num) hinj hcyc rfl rfl hnod
    ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · exact inner_foot_pos F hag hbg hcg
    · rw [Finset.mem_singleton] at ht'; subst ht'; exact ht1
  · intro t ht htf
    have htg : t ≠ g := by intro h; subst h; simp at ht
    have htt : t ≠ t1 := by intro h; subst h; simp at ht
    by_cases hct : c ∈ s0x_S24 t
    · refine inner_foot_neg F h0 h1 hct ?_
      by_contra hn; push Not at hn
      rcases hcomb t hn.1 hn.2 with h | h
      · exact htf h
      · exact htg h
    · exact hfree t htf htg htt hct
  · exact uni3 _ d1 d2 d3

/-- Rule A, contrapositive form with a free-facet set `Fr`. -/
theorem ruleA_ex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g : Fin 9} {a b c e : Fin 7}
    (hfac : s0x_S24 f = {a, b, c}) (hgfac : s0x_S24 g = {a, b, e}) (hab : a ≠ b)
    (hcg : c ∉ s0x_S24 g)
    (hinj : Function.Injective (ruleRim3 a b e))
    (hnod : ∀ i : ZMod 3, (ruleRim3 a b e) i ≠ c)
    (hcyc : S0xCycUD s0x_S24 (ruleRim3 a b e) {g} (Finset.univ \ {g}))
    (hcomb : ∀ t, a ∈ s0x_S24 t → b ∈ s0x_S24 t → t = f ∨ t = g)
    {Fr : Finset (Fin 9)} (hFr : ∀ t, t ≠ f → t ≠ g → c ∉ s0x_S24 t → t ∈ Fr)
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (hz : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x e, footVec (x a) (x b) (x c)⟫)
    (hlc : ¬ LCRows F f a b c) :
    ∃ t ∈ Fr, 0 ≤ ⟪F.N t, footVec (x a) (x b) (x c)⟫ := by
  by_contra hcon
  push Not at hcon
  exact hlc (lcRows_ruleA F hfac hgfac hab hcg hinj hnod hcyc hcomb h0 h1
    (fun t htf htg hct => hcon t (hFr t htf htg hct)) hz)

/-- Rule B, contrapositive form with a free-facet set `Fr` (not containing `t1`). -/
theorem ruleB_ex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f g t1 : Fin 9} {a b c e p q : Fin 7}
    (hfac : s0x_S24 f = {a, b, c}) (hgfac : s0x_S24 g = {a, b, e}) (hab : a ≠ b)
    (hcg : c ∉ s0x_S24 g)
    (hinj : Function.Injective (ruleRim4 a b p q))
    (hnod : ∀ i : ZMod 4, (ruleRim4 a b p q) i ≠ c)
    (hcyc : S0xCycUD s0x_S24 (ruleRim4 a b p q) {g, t1} (Finset.univ \ {g, t1}))
    (hcomb : ∀ t, a ∈ s0x_S24 t → b ∈ s0x_S24 t → t = f ∨ t = g)
    {Fr : Finset (Fin 9)} (hFr : ∀ t, t ≠ f → t ≠ g → t ≠ t1 → c ∉ s0x_S24 t → t ∈ Fr)
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (d1 : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x p, footVec (x a) (x b) (x c)⟫)
    (d2 : ⟪x b, footVec (x a) (x b) (x c)⟫ ≠ ⟪x q, footVec (x a) (x b) (x c)⟫)
    (d3 : ⟪x p, footVec (x a) (x b) (x c)⟫ ≠ ⟪x q, footVec (x a) (x b) (x c)⟫)
    (hlc : ¬ LCRows F f a b c) :
    ⟪F.N t1, footVec (x a) (x b) (x c)⟫ ≤ 0 ∨ ∃ t ∈ Fr, 0 ≤ ⟪F.N t, footVec (x a) (x b) (x c)⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  exact hlc (lcRows_ruleB F hfac hgfac hab hcg hinj hnod hcyc hcomb h0 h1 hc1
    (fun t htf htg htt hct => hc2 t (hFr t htf htg htt hct)) d1 d2 d3)

/-! ### Letter f4(4,6,0): f_opp = f8 = {3, 4, 6}, free = {5, 6, 7} -/

/-- Rule A for f4(4,6,0) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `6` and `3` differ at the view. -/
theorem ruleA_f4_460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (hz : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) (hlc : ¬ LCRows F 4 4 6 0) :
    ∃ t ∈ ({5, 6, 7} : Finset (Fin 9)), cdot F t 4 6 0 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 4) (g := 8) (a := 4) (b := 6) (c := 0) (e := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {5, 6, 7}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f4(4,6,0) with t1 = f7: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 2, 3` pairwise distinct at the view. -/
theorem ruleB_f4_460_t7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (d1 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫) (d2 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d3 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) (hlc : ¬ LCRows F 4 4 6 0) :
    0 ≤ cdot F 7 4 6 0 ∨ ∃ t ∈ ({5, 6} : Finset (Fin 9)), cdot F t 4 6 0 ≤ 0 := by
  rcases ruleB_ex F (f := 4) (g := 8) (t1 := 7) (a := 4) (b := 6) (c := 0) (e := 3)
    (p := 2) (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {5, 6}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f2(2,5,0): f_opp = f6 = {2, 3, 5}, free = {5, 7, 8} -/

/-- Rule A for f2(2,5,0) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `5` and `3` differ at the view. -/
theorem ruleA_f2_250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (hz : ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 3, footVec (x 2) (x 5) (x 0)⟫) (hlc : ¬ LCRows F 2 2 5 0) :
    ∃ t ∈ ({5, 7, 8} : Finset (Fin 9)), cdot F t 2 5 0 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 2) (g := 6) (a := 2) (b := 5) (c := 0) (e := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {5, 7, 8}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f2(2,5,0) with t1 = f7: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `5, 3, 6` pairwise distinct at the view. -/
theorem ruleB_f2_250_t7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (d1 : ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 3, footVec (x 2) (x 5) (x 0)⟫) (d2 : ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫)
    (d3 : ⟪x 3, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫) (hlc : ¬ LCRows F 2 2 5 0) :
    0 ≤ cdot F 7 2 5 0 ∨ ∃ t ∈ ({5, 8} : Finset (Fin 9)), cdot F t 2 5 0 ≤ 0 := by
  rcases ruleB_ex F (f := 2) (g := 6) (t1 := 7) (a := 2) (b := 5) (c := 0) (e := 3)
    (p := 3) (q := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {5, 8}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f8(4,6,3): f_opp = f4 = {0, 4, 6}, free = {0, 1, 2, 5} -/

/-- Rule A for f8(4,6,3) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `6` and `0` differ at the view. -/
theorem ruleA_f8_463 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1)
    (hz : ⟪x 6, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 4) (x 6) (x 3)⟫) (hlc : ¬ LCRows F 8 4 6 3) :
    ∃ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), cdot F t 4 6 3 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 8) (g := 4) (a := 4) (b := 6) (c := 3) (e := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 2, 5}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f8(4,6,3) with t1 = f1: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 1, 0` pairwise distinct at the view. -/
theorem ruleB_f8_463_t1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1)
    (d1 : ⟪x 6, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 3)⟫) (d2 : ⟪x 6, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 4) (x 6) (x 3)⟫)
    (d3 : ⟪x 1, footVec (x 4) (x 6) (x 3)⟫ ≠ ⟪x 0, footVec (x 4) (x 6) (x 3)⟫) (hlc : ¬ LCRows F 8 4 6 3) :
    0 ≤ cdot F 1 4 6 3 ∨ ∃ t ∈ ({0, 2, 5} : Finset (Fin 9)), cdot F t 4 6 3 ≤ 0 := by
  rcases ruleB_ex F (f := 8) (g := 4) (t1 := 1) (a := 4) (b := 6) (c := 3) (e := 0)
    (p := 1) (q := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 2, 5}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f6(2,5,3): f_opp = f2 = {0, 2, 5}, free = {0, 1, 4, 5} -/

/-- Rule A for f6(2,5,3) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `5` and `0` differ at the view. -/
theorem ruleA_f6_253 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 5) (x 3)) (h1 : footLam (x 2) (x 5) (x 3) < 1)
    (hz : ⟪x 5, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 5) (x 3)⟫) (hlc : ¬ LCRows F 6 2 5 3) :
    ∃ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), cdot F t 2 5 3 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 6) (g := 2) (a := 2) (b := 5) (c := 3) (e := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 4, 5}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f6(2,5,3) with t1 = f0: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `5, 0, 1` pairwise distinct at the view. -/
theorem ruleB_f6_253_t0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 5) (x 3)) (h1 : footLam (x 2) (x 5) (x 3) < 1)
    (d1 : ⟪x 5, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 0, footVec (x 2) (x 5) (x 3)⟫) (d2 : ⟪x 5, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 2) (x 5) (x 3)⟫)
    (d3 : ⟪x 0, footVec (x 2) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 2) (x 5) (x 3)⟫) (hlc : ¬ LCRows F 6 2 5 3) :
    0 ≤ cdot F 0 2 5 3 ∨ ∃ t ∈ ({1, 4, 5} : Finset (Fin 9)), cdot F t 2 5 3 ≤ 0 := by
  rcases ruleB_ex F (f := 6) (g := 2) (t1 := 0) (a := 2) (b := 5) (c := 3) (e := 0)
    (p := 0) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {1, 4, 5}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f8(3,6,4): f_opp = f7 = {2, 3, 6}, free = {0, 1, 2, 5, 6} -/

/-- Rule A for f8(3,6,4) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `6` and `2` differ at the view. -/
theorem ruleA_f8_364 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 6) (x 4)) (h1 : footLam (x 3) (x 6) (x 4) < 1)
    (hz : ⟪x 6, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 3) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 8 3 6 4) :
    ∃ t ∈ ({0, 1, 2, 5, 6} : Finset (Fin 9)), cdot F t 3 6 4 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 8) (g := 7) (a := 3) (b := 6) (c := 4) (e := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 2, 5, 6}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f8(3,6,4) with t1 = f5: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 1, 2` pairwise distinct at the view. -/
theorem ruleB_f8_364_t5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 6) (x 4)) (h1 : footLam (x 3) (x 6) (x 4) < 1)
    (d1 : ⟪x 6, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 1, footVec (x 3) (x 6) (x 4)⟫) (d2 : ⟪x 6, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 3) (x 6) (x 4)⟫)
    (d3 : ⟪x 1, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 3) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 8 3 6 4) :
    0 ≤ cdot F 5 3 6 4 ∨ ∃ t ∈ ({0, 1, 2, 6} : Finset (Fin 9)), cdot F t 3 6 4 ≤ 0 := by
  rcases ruleB_ex F (f := 8) (g := 7) (t1 := 5) (a := 3) (b := 6) (c := 4) (e := 2)
    (p := 1) (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 2, 6}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f8(3,6,4) with t1 = f6: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 2, 5` pairwise distinct at the view. -/
theorem ruleB_f8_364_t6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 3) (x 6) (x 4)) (h1 : footLam (x 3) (x 6) (x 4) < 1)
    (d1 : ⟪x 6, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 3) (x 6) (x 4)⟫) (d2 : ⟪x 6, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 5, footVec (x 3) (x 6) (x 4)⟫)
    (d3 : ⟪x 2, footVec (x 3) (x 6) (x 4)⟫ ≠ ⟪x 5, footVec (x 3) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 8 3 6 4) :
    0 ≤ cdot F 6 3 6 4 ∨ ∃ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), cdot F t 3 6 4 ≤ 0 := by
  rcases ruleB_ex F (f := 8) (g := 7) (t1 := 6) (a := 3) (b := 6) (c := 4) (e := 2)
    (p := 2) (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 2, 5}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f6(2,3,5): f_opp = f7 = {2, 3, 6}, free = {0, 1, 4, 5, 8} -/

/-- Rule A for f6(2,3,5) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `3` and `6` differ at the view. -/
theorem ruleA_f6_235 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 3) (x 5)) (h1 : footLam (x 2) (x 3) (x 5) < 1)
    (hz : ⟪x 3, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 6, footVec (x 2) (x 3) (x 5)⟫) (hlc : ¬ LCRows F 6 2 3 5) :
    ∃ t ∈ ({0, 1, 4, 5, 8} : Finset (Fin 9)), cdot F t 2 3 5 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 6) (g := 7) (a := 2) (b := 3) (c := 5) (e := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 4, 5, 8}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f6(2,3,5) with t1 = f5: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `3, 6, 1` pairwise distinct at the view. -/
theorem ruleB_f6_235_t5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 3) (x 5)) (h1 : footLam (x 2) (x 3) (x 5) < 1)
    (d1 : ⟪x 3, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 6, footVec (x 2) (x 3) (x 5)⟫) (d2 : ⟪x 3, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 1, footVec (x 2) (x 3) (x 5)⟫)
    (d3 : ⟪x 6, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 1, footVec (x 2) (x 3) (x 5)⟫) (hlc : ¬ LCRows F 6 2 3 5) :
    0 ≤ cdot F 5 2 3 5 ∨ ∃ t ∈ ({0, 1, 4, 8} : Finset (Fin 9)), cdot F t 2 3 5 ≤ 0 := by
  rcases ruleB_ex F (f := 6) (g := 7) (t1 := 5) (a := 2) (b := 3) (c := 5) (e := 6)
    (p := 6) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 4, 8}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f6(2,3,5) with t1 = f8: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `3, 4, 6` pairwise distinct at the view. -/
theorem ruleB_f6_235_t8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 3) (x 5)) (h1 : footLam (x 2) (x 3) (x 5) < 1)
    (d1 : ⟪x 3, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 4, footVec (x 2) (x 3) (x 5)⟫) (d2 : ⟪x 3, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 6, footVec (x 2) (x 3) (x 5)⟫)
    (d3 : ⟪x 4, footVec (x 2) (x 3) (x 5)⟫ ≠ ⟪x 6, footVec (x 2) (x 3) (x 5)⟫) (hlc : ¬ LCRows F 6 2 3 5) :
    0 ≤ cdot F 8 2 3 5 ∨ ∃ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), cdot F t 2 3 5 ≤ 0 := by
  rcases ruleB_ex F (f := 6) (g := 7) (t1 := 8) (a := 2) (b := 3) (c := 5) (e := 6)
    (p := 4) (q := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 1, 4, 5}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f4(0,6,4): f_opp = f1 = {0, 1, 6}, free = {0, 2, 5, 6, 7} -/

/-- Rule A for f4(0,6,4) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `6` and `1` differ at the view. -/
theorem ruleA_f4_064 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 6) (x 4)) (h1 : footLam (x 0) (x 6) (x 4) < 1)
    (hz : ⟪x 6, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 1, footVec (x 0) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 4 0 6 4) :
    ∃ t ∈ ({0, 2, 5, 6, 7} : Finset (Fin 9)), cdot F t 0 6 4 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 4) (g := 1) (a := 0) (b := 6) (c := 4) (e := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 2, 5, 6, 7}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f4(0,6,4) with t1 = f0: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 1, 2` pairwise distinct at the view. -/
theorem ruleB_f4_064_t0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 6) (x 4)) (h1 : footLam (x 0) (x 6) (x 4) < 1)
    (d1 : ⟪x 6, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 1, footVec (x 0) (x 6) (x 4)⟫) (d2 : ⟪x 6, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫)
    (d3 : ⟪x 1, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 4 0 6 4) :
    0 ≤ cdot F 0 0 6 4 ∨ ∃ t ∈ ({2, 5, 6, 7} : Finset (Fin 9)), cdot F t 0 6 4 ≤ 0 := by
  rcases ruleB_ex F (f := 4) (g := 1) (t1 := 0) (a := 0) (b := 6) (c := 4) (e := 1)
    (p := 1) (q := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {2, 5, 6, 7}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f4(0,6,4) with t1 = f5: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `6, 2, 1` pairwise distinct at the view. -/
theorem ruleB_f4_064_t5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 6) (x 4)) (h1 : footLam (x 0) (x 6) (x 4) < 1)
    (d1 : ⟪x 6, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) (d2 : ⟪x 6, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 1, footVec (x 0) (x 6) (x 4)⟫)
    (d3 : ⟪x 2, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 1, footVec (x 0) (x 6) (x 4)⟫) (hlc : ¬ LCRows F 4 0 6 4) :
    0 ≤ cdot F 5 0 6 4 ∨ ∃ t ∈ ({0, 2, 6, 7} : Finset (Fin 9)), cdot F t 0 6 4 ≤ 0 := by
  rcases ruleB_ex F (f := 4) (g := 1) (t1 := 5) (a := 0) (b := 6) (c := 4) (e := 1)
    (p := 2) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {0, 2, 6, 7}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-! ### Letter f2(0,2,5): f_opp = f0 = {0, 1, 2}, free = {1, 4, 5, 7, 8} -/

/-- Rule A for f2(0,2,5) (Carbon sign): if `cdot t <= 0` fails for all free facets, LCRows; so `not LCRows`
gives a free facet with `cdot <= 0`.  Extra: heights of `2` and `1` differ at the view. -/
theorem ruleA_f2_025 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 2) (x 5)) (h1 : footLam (x 0) (x 2) (x 5) < 1)
    (hz : ⟪x 2, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 1, footVec (x 0) (x 2) (x 5)⟫) (hlc : ¬ LCRows F 2 0 2 5) :
    ∃ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)), cdot F t 0 2 5 ≤ 0 := by
  obtain ⟨t, ht, hp⟩ := ruleA_ex F (f := 2) (g := 0) (a := 0) (b := 2) (c := 5) (e := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {1, 4, 5, 7, 8}) (by decide) h0 h1 hz hlc
  exact ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f2(0,2,5) with t1 = f1: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `2, 1, 6` pairwise distinct at the view. -/
theorem ruleB_f2_025_t1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 2) (x 5)) (h1 : footLam (x 0) (x 2) (x 5) < 1)
    (d1 : ⟪x 2, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 1, footVec (x 0) (x 2) (x 5)⟫) (d2 : ⟪x 2, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 6, footVec (x 0) (x 2) (x 5)⟫)
    (d3 : ⟪x 1, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 6, footVec (x 0) (x 2) (x 5)⟫) (hlc : ¬ LCRows F 2 0 2 5) :
    0 ≤ cdot F 1 0 2 5 ∨ ∃ t ∈ ({4, 5, 7, 8} : Finset (Fin 9)), cdot F t 0 2 5 ≤ 0 := by
  rcases ruleB_ex F (f := 2) (g := 0) (t1 := 1) (a := 0) (b := 2) (c := 5) (e := 1)
    (p := 1) (q := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {4, 5, 7, 8}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- Rule B for f2(0,2,5) with t1 = f5: not LCRows gives `0 <= cdot t1` or another free facet with
`cdot <= 0`.  Extra: heights of `2, 6, 1` pairwise distinct at the view. -/
theorem ruleB_f2_025_t5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 2) (x 5)) (h1 : footLam (x 0) (x 2) (x 5) < 1)
    (d1 : ⟪x 2, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 6, footVec (x 0) (x 2) (x 5)⟫) (d2 : ⟪x 2, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 1, footVec (x 0) (x 2) (x 5)⟫)
    (d3 : ⟪x 6, footVec (x 0) (x 2) (x 5)⟫ ≠ ⟪x 1, footVec (x 0) (x 2) (x 5)⟫) (hlc : ¬ LCRows F 2 0 2 5) :
    0 ≤ cdot F 5 0 2 5 ∨ ∃ t ∈ ({1, 4, 7, 8} : Finset (Fin 9)), cdot F t 0 2 5 ≤ 0 := by
  rcases ruleB_ex F (f := 2) (g := 0) (t1 := 5) (a := 0) (b := 2) (c := 5) (e := 1)
    (p := 6) (q := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Fr := {1, 4, 7, 8}) (by decide) h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact Or.inl ((cdot_nonneg_iff F).2 h)
  · exact Or.inr ⟨t, ht, (cdot_le_iff F).2 hp⟩

/-- **Catalogue form** for f4(4,6,0) (Carbon sign): `not LCRows`, `0 < lam < 1`, `not FacetCellF` and the
extra rim-height distinctness hypotheses (z6 ≠ z2, z6 ≠ z3, z2 ≠ z3 (Res460, case N5<0,N6<0)) give `N7 . m <= 0 /\ (N5 . m <= 0 \/ N6 . m <= 0)`.
The first conjunct is `n7_pos460` (strict, from `not FacetCellF`), the second is Rule B with `t1 = f7`. -/
theorem cat_f4_460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (d1 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d2 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d3 : ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) (hlc : ¬ LCRows F 4 4 6 0) :
    cdot F 7 4 6 0 ≤ 0 ∧ (cdot F 5 4 6 0 ≤ 0 ∨ cdot F 6 4 6 0 ≤ 0) := by
  have n7 := n7_pos460 F hFC h0 h1
  have c7 : cdot F 7 4 6 0 < 0 := by unfold cdot; linarith
  refine ⟨c7.le, ?_⟩
  rcases ruleB_f4_460_t7 F h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact absurd h (not_le.2 c7)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp

/-- **Catalogue form** for f2(2,5,0) (Carbon sign): `not LCRows`, `0 < lam < 1`, `not FacetCellF` and the
extra rim-height distinctness hypotheses (z5 ≠ z3, z5 ≠ z6, z3 ≠ z6) give `N7 . m <= 0 /\ (N5 . m <= 0 \/ N8 . m <= 0)`.
The first conjunct is `n7_pos250` (strict, from `not FacetCellF`), the second is Rule B with `t1 = f7`. -/
theorem cat_f2_250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (d1 : ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 3, footVec (x 2) (x 5) (x 0)⟫)
    (d2 : ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫)
    (d3 : ⟪x 3, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫) (hlc : ¬ LCRows F 2 2 5 0) :
    cdot F 7 2 5 0 ≤ 0 ∧ (cdot F 5 2 5 0 ≤ 0 ∨ cdot F 8 2 5 0 ≤ 0) := by
  have n7 := n7_pos250 F hFC h0 h1
  have c7 : cdot F 7 2 5 0 < 0 := by unfold cdot; linarith
  refine ⟨c7.le, ?_⟩
  rcases ruleB_f2_250_t7 F h0 h1 d1 d2 d3 hlc with h | ⟨t, ht, hp⟩
  · exact absurd h (not_le.2 c7)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp

end Minimality.LetterRuleAB
