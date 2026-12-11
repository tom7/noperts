module

public import Minimality.OffBandWlog
public import Minimality.TailEVT
public import Minimality.EdgeTiltBD
public import Minimality.GenericLeaves

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandView36

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.T24 Minimality.Frame
  Minimality.T24.TailCerts
  Minimality.T24.ResidueRows Minimality.TailFlipFacet
  Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.TailWire Minimality.TailSplit Minimality.TailK2Wire Minimality.TailK2Close
  Minimality.T24.Sym Minimality.TailMirror Minimality.TailLam2Split Minimality.OpenSeven
  Minimality.HeadMirrorMid Minimality.TailAssembly Minimality.T24.ChamberAssembly Minimality.T24.M4
  Minimality.TailEVT Minimality.OffBandWlog

/-! ### Ranks of five real numbers and the finite cover -/

/-- Rank (number of strictly smaller entries) of `z i`. -/
noncomputable def rk552 (z : Fin 5 → ℝ) (i : Fin 5) : Fin 5 :=
  ⟨(univ.filter fun j => z j < z i).card, by
    have h : (univ.filter fun j => z j < z i) ⊂ univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨i, Finset.mem_univ _, by simp⟩
    have := Finset.card_lt_card h
    simpa using this⟩

theorem rk552_lt_iff (z : Fin 5 → ℝ) (i j : Fin 5) : z i < z j ↔ rk552 z i < rk552 z j := by
  simp only [rk552, Fin.mk_lt_mk]
  constructor
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [h], by simp⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      linarith
  · intro h
    by_contra hn
    push Not at hn
    have hs : (univ.filter fun k => z k < z j) ⊆ (univ.filter fun k => z k < z i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      linarith
    exact absurd (Finset.card_le_card hs) (not_le.2 h)

theorem rk552_eq_of_eq (z : Fin 5 → ℝ) (i j : Fin 5) (h : rk552 z i = rk552 z j) : z i = z j := by
  rcases lt_trichotomy (z i) (z j) with h1 | h1 | h1
  · exact absurd h (ne_of_lt ((rk552_lt_iff z i j).1 h1))
  · exact h1
  · exact absurd h (ne_of_gt ((rk552_lt_iff z j i).1 h1))

/-- Cycle position `i : ZMod 5` of the rim `0 4 6 2 5` as an index of `![0, 2, 4, 5, 6]`
(vertices `0 2 4 5 6` are indices `0 1 2 3 4`). -/
def cp552 : ZMod 5 → Fin 5 := ![0, 2, 4, 1, 3]

def idx552 : Fin 5 → Fin 7 := ![0, 2, 4, 5, 6]

theorem cLink3_eq : ∀ i, cLink3 i = idx552 (cp552 i) := by decide

/-- No weak alternating quadruple in the rim order of the ranks. -/
def NoViol (r : Fin 5 → Fin 5) : Prop :=
  ∀ B : ZMod 5, ∀ b c d : Fin 5, 0 < b.val → b.val < c.val → c.val < d.val →
    r (cp552 B) < r (cp552 (B + (b.val : ℕ))) ∨ r (cp552 (B + (c.val : ℕ))) < r (cp552 (B + (b.val : ℕ))) ∨
    r (cp552 B) < r (cp552 (B + (d.val : ℕ))) ∨ r (cp552 (B + (c.val : ℕ))) < r (cp552 (B + (d.val : ℕ)))

instance (r : Fin 5 → Fin 5) : Decidable (NoViol r) := by
  unfold NoViol; infer_instance

set_option maxRecDepth 100000 in
/-- Finite cover: the four facts (`r 0 = z0`, `r 1 = z2`, `r 2 = z4`, `r 3 = z5`, `r 4 = z6`)
and `z2 ≠ z6` leave no weak alternating rim quadruple, or one of the two depth-separated pairs. -/
theorem fin_cover : ∀ r : Fin 5 → Fin 5,
    r 0 < r 1 → r 2 < r 4 → r 3 < r 1 → r 0 < r 4 → r 1 ≠ r 4 →
    NoViol r ∨ (r 2 < r 1 ∧ r 1 < r 4) ∨ (r 3 < r 4 ∧ r 4 < r 1) := by
  decide +kernel

theorem robUni_of_noViol (x : Fin 7 → ℝ³) (b d1 d2 : ℝ³)
    (h : NoViol (rk552 (fun i => ⟪x (idx552 i), b⟫))) :
    Minimality.LexCell.RobUniLex
      (fun i : ZMod 5 => (⟪x (cLink3 i), b⟫, ⟪x (cLink3 i), d1⟫, ⟪x (cLink3 i), d2⟫)) := by
  intro B b' c d hb hbc hcd hd
  have key : ∀ u v : ZMod 5, rk552 (fun i => ⟪x (idx552 i), b⟫) (cp552 u) < rk552 (fun i => ⟪x (idx552 i), b⟫) (cp552 v) →
      Minimality.LexCell.LexLt3 (⟪x (cLink3 u), b⟫, ⟪x (cLink3 u), d1⟫, ⟪x (cLink3 u), d2⟫)
        (⟪x (cLink3 v), b⟫, ⟪x (cLink3 v), d1⟫, ⟪x (cLink3 v), d2⟫) := by
    intro u v huv
    have := (rk552_lt_iff (fun i => ⟪x (idx552 i), b⟫) _ _).2 huv
    left
    simp only [cLink3_eq]
    linarith
  rcases h B ⟨b', by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ hb hbc hcd with h1 | h1 | h1 | h1
  · exact Or.inl (key _ _ h1)
  · exact Or.inr (Or.inl (key _ _ h1))
  · exact Or.inr (Or.inr (Or.inl (key _ _ h1)))
  · exact Or.inr (Or.inr (Or.inr (key _ _ h1)))

/-! ### Facet signs at `u = x 6 - x 3` -/

section facets
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

theorem up552 {p J : Fin 7} (t : Fin 9) (hJ : J ∈ s0x_S24 t) (hp : p ∉ s0x_S24 t) :
    0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ, zero_sub, neg_pos]
  exact F.neg t p hp

theorem dn552 {p J : Fin 7} (t : Fin 9) (hp : p ∈ s0x_S24 t) (hJ : J ∉ s0x_S24 t) :
    ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp, sub_zero]
  exact F.neg t J hJ

/-- Rim `0 4 6 2 5` at `u = x 6 - x 3`, view `u` with tilt `d1 = (x 4 - x 3) + (x 2 - x 3)`:
the lex cell leaf, from rank-level robust unimodality of the depths. -/
theorem lexAny_view36 (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (h : NoViol (rk552 (fun i => ⟪x (idx552 i), x 6 - x 3⟫))) : Gen.LexAny F := by
  refine ⟨5, inferInstance, cLink3, ULink3, DLink3, x 6 - x 3, (x 4 - x 3) + (x 2 - x 3), 0,
    by norm_num, inj_cLink3, cyc_cLink3, ?_, ?_, robUni_of_noViol x _ _ _ h⟩
  · intro t ht
    simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    left
    rcases ht with rfl | rfl | rfl | rfl
    · exact up552 F 1 (by decide) (by decide)
    · exact hC
    · exact up552 F 4 (by decide) (by decide)
    · exact up552 F 5 (by decide) (by decide)
  · intro t ht
    simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · left; exact neg_pos.2 (dn552 F 3 (by decide) (by decide))
    · left; exact neg_pos.2 (dn552 F 6 (by decide) (by decide))
    · right
      refine ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide)]; simp
      · rw [inner_add_right, F.inner_sub, F.inner_sub, F.zero 7 3 (by decide),
          F.zero 7 2 (by decide)]
        have := F.neg 7 4 (by decide)
        linarith
    · right
      refine ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 3 (by decide)]; simp
      · rw [inner_add_right, F.inner_sub, F.inner_sub, F.zero 8 3 (by decide),
          F.zero 8 4 (by decide)]
        have := F.neg 8 2 (by decide)
        linarith

/-- Pair `(3, 2)` at `u = x 6 - x 3`: `z5, z0, z4 < z6 < z2` (`z6` separates `{2} | {5, 0, 4}`). -/
theorem isRupert_view36_pat2 (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 3 2)
    (hz5 : ⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hz0 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hz4 : ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hz2 : ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hz : DepthSepZ (fun i => ⟪x (cLink3 i), x 6 - x 3⟫) 3 2 := by
    left
    have hval : ((3 - 2 : ZMod 5).val) = 1 := by decide
    rw [hval]
    refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs5 => ?_⟩
    · interval_cases s; push_cast
      · simpa only [show cLink3 (2 + 1) = 2 by decide, show cLink3 2 = 6 by decide] using hz2
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (2 + 2) = 5 by decide, show cLink3 2 = 6 by decide] using hz5
      · simpa only [show cLink3 (2 + 3) = 0 by decide, show cLink3 2 = 6 by decide] using hz0
      · simpa only [show cLink3 (2 + 4) = 4 by decide, show cLink3 2 = 6 by decide] using hz4
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cLink3 cyc_cLink3 (F₁ := 7) (F₂ := 8) (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h7 h8 => ?_) hpp hz
  · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact up552 F 1 (by decide) (by decide)
    · exact hC
    · exact up552 F 4 (by decide) (by decide)
    · exact up552 F 5 (by decide) (by decide)
  · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact dn552 F 3 (by decide) (by decide)
    · exact dn552 F 6 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8

/-- **View 36, four depth facts.**  `z_i = ⟪x i, x 6 - x 3⟫`. -/
theorem isRupert_view36_facts (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hpp1 : ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 1 3)
    (hpp2 : ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 3 2)
    (h26 : ⟪x 2, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫)
    (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (h46 : ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (h52 : ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (h06 : ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    IsRupert (univ.image x) := by
  set zf : Fin 5 → ℝ := fun i => ⟪x (idx552 i), x 6 - x 3⟫ with hzf
  have hne : rk552 zf 1 ≠ rk552 zf 4 := fun h => h26 (rk552_eq_of_eq zf 1 4 h)
  rcases fin_cover (rk552 zf) ((rk552_lt_iff zf 0 1).1 h02) ((rk552_lt_iff zf 2 4).1 h46)
      ((rk552_lt_iff zf 3 1).1 h52) ((rk552_lt_iff zf 0 4).1 h06) hne with hnv | ⟨a1, a2⟩ | ⟨a3, a4⟩
  · exact Gen.lexAny_isRupert F (EdgeViewLink.inj_of_fac24 F) (lexAny_view36 F hC hnv)
  · exact isRupert_tail_T36 F hC hpp1 ((rk552_lt_iff zf 2 1).2 a1) h02 h52 ((rk552_lt_iff zf 1 4).2 a2)
  · exact isRupert_view36_pat2 F hC hpp2 ((rk552_lt_iff zf 3 4).2 a3) h06 h46 ((rk552_lt_iff zf 4 1).2 a4)

end facets

/-! ### The OffBandHalf reduction -/

/-- The four depth facts at view `x 6 - x 3` (the last one weak), the strict sign of facet 2, the
tie `z2 ≠ z6` and the two parallel pairs of the rim `0 4 6 2 5`, or `IsRupert`. -/
def OffBandFacts : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F →
      IsRupert (univ.image x) ∨
        (⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧
         ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ ≤ ⟪x 6, x 6 - x 3⟫ ∧
         0 < ⟪F.N 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫ ∧
         ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 1 3 ∧
         ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 3 2)

/-- The tie `z0 = z6` at view `x 6 - x 3`. -/
def OffBandF06Tie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → ⟪x 0, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ →
      IsRupert (univ.image x)

theorem offBandHalf_of (h1 : OffBandFacts) (h2 : OffBandF06Tie) : OffBandHalf := by
  intro x F s t hdom hT hr hL hC hLD hg hsig
  rcases h1 x F s t hdom hT hr hL hC hLD hg hsig with hR |
    ⟨h02, h46, h52, h06, hC', h26, pp1, pp2⟩
  · exact hR
  rcases h06.lt_or_eq with hlt | heq
  · exact isRupert_view36_facts F hC' pp1 pp2 h26 h02 h46 h52 hlt
  · exact h2 x F s t hdom hT hr hL hC hLD hg hsig heq

end Minimality.OffBandView36
