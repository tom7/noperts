module

public import Minimality.TailBandTies
public import Minimality.EdgeTiltBD

@[expose] public section

namespace Minimality.TailBandTriple

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.MidQuad Minimality.MidQuad2 Minimality.T24 Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner Minimality.TailLam2Split Minimality.TailBandTies Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.Frame Minimality.T24.SAT Minimality.UnionQuad Minimality.TailBand

/-- Decidable bounded form of `DepthSepZ` on a 4-cycle of naturals. -/
def DSd (v : ZMod 4 → ℕ) (a c : ZMod 4) : Prop :=
  ((∀ s ∈ Finset.range 4, 0 < s → s ≤ (a - c).val → v c < v (c + s)) ∧
      ∀ s ∈ Finset.range 4, (a - c).val < s → v (c + s) < v c) ∨
    ((∀ s ∈ Finset.range 4, 0 < s → s ≤ (a - c).val → v (c + s) < v c) ∧
      ∀ s ∈ Finset.range 4, (a - c).val < s → v c < v (c + s))

instance (v : ZMod 4 → ℕ) (a c : ZMod 4) : Decidable (DSd v a c) := by unfold DSd; infer_instance

theorem DSd.depthSepZ {y : ZMod 4 → ℝ} {v : ZMod 4 → ℕ} (hyv : ∀ i j, y i < y j ↔ v i < v j)
    {a c : ZMod 4} (h : DSd v a c) : DepthSepZ y a c := by
  have hval : ∀ a c : ZMod 4, (a - c).val < 4 := fun a c => ZMod.val_lt _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨fun s hs hsl => (hyv _ _).2 (h1 s (Finset.mem_range.2 (by have := hval a c; omega)) hs hsl),
      fun s hs hsl => (hyv _ _).2 (h2 s (Finset.mem_range.2 hsl) hs)⟩
  · right
    exact ⟨fun s hs hsl => (hyv _ _).2 (h1 s (Finset.mem_range.2 (by have := hval a c; omega)) hs hsl),
      fun s hs hsl => (hyv _ _).2 (h2 s (Finset.mem_range.2 hsl) hs)⟩

def q36 (σ : Equiv.Perm (Fin 5)) : ZMod 4 → ℕ := fun i =>
  (![σ 0, σ 1, σ 4, σ 3] : Fin 4 → Fin 5) i |>.val
def q63 (σ : Equiv.Perm (Fin 5)) : ZMod 4 → ℕ := fun i =>
  (![σ 0, σ 1, σ 2, σ 3] : Fin 4 → Fin 5) i |>.val

def PCond (σ τ : Equiv.Perm (Fin 5)) : Prop :=
  σ 2 < σ 4 ∧ τ 2 < τ 4 ∧
  ¬ ((σ 0 < σ 1 ∧ σ 2 < σ 1 ∧ σ 4 < σ 1 ∧ σ 0 < σ 3 ∧ σ 2 < σ 3 ∧ σ 4 < σ 3) ∨
     (σ 1 < σ 0 ∧ σ 1 < σ 2 ∧ σ 1 < σ 4 ∧ σ 3 < σ 0 ∧ σ 3 < σ 2 ∧ σ 3 < σ 4)) ∧
  ¬ ((τ 0 < τ 1 ∧ τ 2 < τ 1 ∧ τ 4 < τ 1 ∧ τ 0 < τ 3 ∧ τ 2 < τ 3 ∧ τ 4 < τ 3) ∨
     (τ 1 < τ 0 ∧ τ 1 < τ 2 ∧ τ 1 < τ 4 ∧ τ 3 < τ 0 ∧ τ 3 < τ 2 ∧ τ 3 < τ 4)) ∧
  ¬ (σ 1 < σ 0 ∧ σ 3 < σ 0 ∧ τ 0 < τ 1 ∧ τ 0 < τ 3)

def PGood (L : List (ZMod 4 × ZMod 4)) (σ τ : Equiv.Perm (Fin 5)) : Prop :=
  (∃ p ∈ L, DSd (q36 σ) p.1 p.2) ∨ ∃ p ∈ L, DSd (q63 τ) p.1 p.2

def LP1 : List (ZMod 4 × ZMod 4) := [(0,3),(1,3),(2,0),(3,2)]
def LP2 : List (ZMod 4 × ZMod 4) := [(0,3),(1,0),(2,0),(3,1)]
def LP3 : List (ZMod 4 × ZMod 4) := [(0,2),(1,0),(2,1),(3,1)]
def LP4 : List (ZMod 4 × ZMod 4) := [(0,2),(1,3),(2,1),(3,2)]

set_option maxRecDepth 100000 in
theorem fin_P1 : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood LP1 σ τ := by
  unfold PCond PGood LP1 q36 q63; decide +kernel
set_option maxRecDepth 100000 in
theorem fin_P2 : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood LP2 σ τ := by
  unfold PCond PGood LP2 q36 q63; decide +kernel
set_option maxRecDepth 100000 in
theorem fin_P3 : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood LP3 σ τ := by
  unfold PCond PGood LP3 q36 q63; decide +kernel
set_option maxRecDepth 100000 in
theorem fin_P4 : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood LP4 σ τ := by
  unfold PCond PGood LP4 q36 q63; decide +kernel

theorem exists_perm_rank (y : Fin 5 → ℝ) (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j, y i < y j ↔ σ i < σ j := by
  refine ⟨(Tuple.sort y).symm, fun i j => ?_⟩
  have hm : Monotone (y ∘ Tuple.sort y) := Tuple.monotone_sort y
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have := hm hn
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    linarith
  · intro h
    have := hm h.le
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    exact lt_of_le_of_ne this (fun e => (ne_of_lt h) (by
      have := hy e; simpa using congrArg (Tuple.sort y).symm this))

theorem pair_transfer (L : List (ZMod 4 × ZMod 4))
    (hfin : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood L σ τ)
    (y w : Fin 5 → ℝ) (hy : Function.Injective y) (hw : Function.Injective w)
    (h36 : y 2 < y 4) (h63 : w 2 < w 4)
    (hnpy : ¬ ((y 0 < y 1 ∧ y 2 < y 1 ∧ y 4 < y 1 ∧ y 0 < y 3 ∧ y 2 < y 3 ∧ y 4 < y 3) ∨
     (y 1 < y 0 ∧ y 1 < y 2 ∧ y 1 < y 4 ∧ y 3 < y 0 ∧ y 3 < y 2 ∧ y 3 < y 4)))
    (hnpw : ¬ ((w 0 < w 1 ∧ w 2 < w 1 ∧ w 4 < w 1 ∧ w 0 < w 3 ∧ w 2 < w 3 ∧ w 4 < w 3) ∨
     (w 1 < w 0 ∧ w 1 < w 2 ∧ w 1 < w 4 ∧ w 3 < w 0 ∧ w 3 < w 2 ∧ w 3 < w 4)))
    (hpat : ¬ (y 1 < y 0 ∧ y 3 < y 0 ∧ w 0 < w 1 ∧ w 0 < w 3)) :
    (∃ p ∈ L, DepthSepZ (z4 (y 0) (y 1) (y 4) (y 3)) p.1 p.2) ∨
    ∃ p ∈ L, DepthSepZ (z4 (w 0) (w 1) (w 2) (w 3)) p.1 p.2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_rank y hy
  obtain ⟨τ, hτ⟩ := exists_perm_rank w hw
  have hσ' : ∀ i j, σ i < σ j ↔ y i < y j := fun i j => (hσ i j).symm
  have hτ' : ∀ i j, τ i < τ j ↔ w i < w j := fun i j => (hτ i j).symm
  have hc : PCond σ τ := by
    unfold PCond; simp only [hσ', hτ']; exact ⟨h36, h63, hnpy, hnpw, hpat⟩
  rcases hfin σ τ hc with ⟨p, hp, hd⟩ | ⟨p, hp, hd⟩
  · left; refine ⟨p, hp, hd.depthSepZ ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z4, q36, hσ] 
  · right; refine ⟨p, hp, hd.depthSepZ ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z4, q63, hτ]


/-! ### Lex order of tilted depths -/

def idx5 : Fin 5 → Fin 7 := ![0, 2, 3, 4, 6]

noncomputable def zz (x : Fin 7 → ℝ³) (i : Fin 5) : ℝ := ⟪x (idx5 i), x 6 - x 3⟫
noncomputable def ff (x : Fin 7 → ℝ³) (l : ℝ) (i : Fin 5) : ℝ :=
  ⟪x (idx5 i), l • (x 4 - x 3) + (x 2 - x 3)⟫

theorem ev_lex (p1 p2 q1 q2 : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (p1 + ε * q1 < p2 + ε * q2 ↔ p1 < p2 ∨ (p1 = p2 ∧ q1 < q2)) := by
  rcases lt_trichotomy p1 p2 with h | h | h
  · have := ev_lin_neg (h := p1 - p2) (m := q1 - q2) (Or.inl (by linarith))
    filter_upwards [this] with ε hε
    exact ⟨fun _ => Or.inl h, fun _ => by nlinarith⟩
  · subst h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    constructor
    · intro hh
      right; refine ⟨rfl, ?_⟩
      by_contra hn; push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hε'.le]
    · rintro (hh | ⟨_, hh⟩)
      · exact absurd hh (lt_irrefl _)
      · nlinarith [mul_pos hε' (sub_pos.2 hh)]
  · have := ev_lin_pos (h := p1 - p2) (m := q1 - q2) (Or.inl (by linarith))
    filter_upwards [this] with ε hε
    exact ⟨fun hh => absurd hh (not_lt.2 (by nlinarith)), fun hh => by
      rcases hh with hh | ⟨hh, _⟩ <;> linarith⟩

noncomputable def lexA (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) : Prop :=
  zz x i < zz x j ∨ (zz x i = zz x j ∧ ff x l i < ff x l j)
noncomputable def lexB (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) : Prop :=
  zz x i < zz x j ∨ (zz x i = zz x j ∧
    (l + 1) * zz x i - ff x l i < (l + 1) * zz x j - ff x l j)

def LexOK (x : Fin 7 → ℝ³) (l ε : ℝ) : Prop := ∀ i j : Fin 5,
  (⟪x (idx5 i), tilt36 x l ε⟫ < ⟪x (idx5 j), tilt36 x l ε⟫ ↔ lexA x l i j) ∧
  (⟪x (idx5 i), -tilt63 x l ε⟫ < ⟪x (idx5 j), -tilt63 x l ε⟫ ↔ lexB x l i j)

theorem inner_t36 (x : Fin 7 → ℝ³) (l ε : ℝ) (i : Fin 5) :
    ⟪x (idx5 i), tilt36 x l ε⟫ = zz x i + ε * ff x l i := by
  simp only [tilt36, zz, ff, inner_add_right, real_inner_smul_right]

theorem inner_t63 (x : Fin 7 → ℝ³) (l ε : ℝ) (i : Fin 5) :
    ⟪x (idx5 i), -tilt63 x l ε⟫ = zz x i + ε * ((l + 1) * zz x i - ff x l i) := by
  simp only [tilt63, zz, ff, inner_neg_right, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

theorem ev_lexOK (x : Fin 7 → ℝ³) (l : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LexOK x l ε := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  filter_upwards [ev_lex (zz x i) (zz x j) (ff x l i) (ff x l j),
    ev_lex (zz x i) (zz x j) ((l + 1) * zz x i - ff x l i) ((l + 1) * zz x j - ff x l j)] with ε h1 h2
  refine ⟨?_, ?_⟩
  · rw [inner_t36, inner_t36]; exact h1
  · rw [inner_t63, inner_t63]; exact h2

theorem lex_total {z1 z2 g1 g2 : ℝ} (hne : z1 = z2 → g1 ≠ g2) :
    (z1 < z2 ∨ (z1 = z2 ∧ g1 < g2)) ∨ (z2 < z1 ∨ (z2 = z1 ∧ g2 < g1)) := by
  rcases lt_trichotomy z1 z2 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy g1 g2 with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact absurd h' (hne h)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private lemma not_pierce_sep_band' {x : Fin 7 → ℝ³} {u : ℝ³}
    (hpierce : ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4) :
    ¬ ((⟪x 0, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 2, u⟫ ∧
        ⟪x 0, u⟫ < ⟪x 4, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 4, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 4, u⟫) ∨
       (⟪x 2, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 6, u⟫ ∧
        ⟪x 4, u⟫ < ⟪x 0, u⟫ ∧ ⟪x 4, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 4, u⟫ < ⟪x 6, u⟫)) := by
  let x' : Fin 7 → ℝ³ := fun i =>
    if i = 0 then x 0
    else if i = 2 then x 3
    else if i = 3 then x 6
    else if i = 5 then x 2
    else if i = 6 then x 4
    else 0
  have hp' : ∃ a0 a2 a3 m5 m6 : ℝ, 0 < a0 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < m5 ∧ 0 < m6 ∧
      a0 + a2 + a3 = 1 ∧ m5 + m6 = 1 ∧
      a0 • x' 0 + a2 • x' 2 + a3 • x' 3 = m5 • x' 5 + m6 • x' 6 := by
    simpa [x'] using hpierce
  simpa [x'] using not_pierce_sep (u := u) hp'

/-- The concrete-`ε` cover: all depth orders at the tilted views `tilt36` and `-tilt63` are decided
lexicographically; one of the 8 options of the list `L` has `DepthSepZ`. -/
theorem pair_at (L : List (ZMod 4 × ZMod 4))
    (hfin : ∀ σ τ : Equiv.Perm (Fin 5), PCond σ τ → PGood L σ τ)
    {x : Fin 7 → ℝ³} {l ε : ℝ}
    (hpierce : ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4)
    (h36 : zz x 2 < zz x 4)
    (hties : ∀ i j : Fin 5, i ≠ j → zz x i = zz x j → ff x l i ≠ ff x l j)
    (htrip : zz x 0 = zz x 1 → zz x 0 = zz x 3 → ff x l 0 < ff x l 1 ∨ ff x l 0 < ff x l 3)
    (hlex : LexOK x l ε) :
    (∃ p ∈ L, DepthSepZ (z4 ⟪x 0, tilt36 x l ε⟫ ⟪x 2, tilt36 x l ε⟫ ⟪x 6, tilt36 x l ε⟫
        ⟪x 4, tilt36 x l ε⟫) p.1 p.2) ∨
    ∃ p ∈ L, DepthSepZ (z4 ⟪x 0, -tilt63 x l ε⟫ ⟪x 2, -tilt63 x l ε⟫ ⟪x 3, -tilt63 x l ε⟫
        ⟪x 4, -tilt63 x l ε⟫) p.1 p.2 := by
  set y : Fin 5 → ℝ := fun i => ⟪x (idx5 i), tilt36 x l ε⟫ with hy
  set w : Fin 5 → ℝ := fun i => ⟪x (idx5 i), -tilt63 x l ε⟫ with hw
  have hyi : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hz : zz x i = zz x j → ff x l i ≠ ff x l j := hties i j hne
    rcases lex_total hz with h | h
    · exact absurd hij (ne_of_lt ((hlex i j).1.2 h))
    · exact absurd hij.symm (ne_of_lt ((hlex j i).1.2 (by simpa [lexA, eq_comm] using h)))
  have hwi : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hz : zz x i = zz x j → (l + 1) * zz x i - ff x l i ≠ (l + 1) * zz x j - ff x l j := by
      intro h1 h2; apply hties i j hne h1; rw [h1] at h2; linarith
    rcases lex_total hz with h | h
    · exact absurd hij (ne_of_lt ((hlex i j).2.2 h))
    · exact absurd hij.symm (ne_of_lt ((hlex j i).2.2 (by simpa [lexB, eq_comm] using h)))
  have hy24 : y 2 < y 4 := (hlex 2 4).1.2 (Or.inl h36)
  have hw24 : w 2 < w 4 := (hlex 2 4).2.2 (Or.inl h36)
  have hnpy := not_pierce_sep_band' (u := tilt36 x l ε) hpierce
  have hnpw := not_pierce_sep_band' (u := -tilt63 x l ε) hpierce
  have hpat : ¬ (y 1 < y 0 ∧ y 3 < y 0 ∧ w 0 < w 1 ∧ w 0 < w 3) := by
    rintro ⟨a1, a3, b1, b3⟩
    have a1' := (hlex 1 0).1.1 a1
    have a3' := (hlex 3 0).1.1 a3
    have b1' := (hlex 0 1).2.1 b1
    have b3' := (hlex 0 3).2.1 b3
    simp only [lexA, lexB] at a1' a3' b1' b3'
    have e1 : zz x 0 = zz x 1 := by
      rcases a1' with h | ⟨h, _⟩ <;> rcases b1' with h' | ⟨h', _⟩ <;> first | exact h'.symm ▸ rfl | linarith
    have e3 : zz x 0 = zz x 3 := by
      rcases a3' with h | ⟨h, _⟩ <;> rcases b3' with h' | ⟨h', _⟩ <;> first | exact h'.symm ▸ rfl | linarith
    have f1 : ff x l 1 < ff x l 0 := by
      rcases a1' with h | ⟨_, h⟩
      · linarith
      · exact h
    have f3 : ff x l 3 < ff x l 0 := by
      rcases a3' with h | ⟨_, h⟩
      · linarith
      · exact h
    rcases htrip e1 e3 with h | h <;> linarith
  exact pair_transfer L hfin y w hyi hwi hy24 hw24 hnpy hnpw hpat

/-! ### Choice of the tilt parameter `l` -/

theorem lin_bad (A B : ℝ) (h : A ≠ 0 ∨ B ≠ 0) : ∃ S : Finset ℝ, ∀ l ∉ S, l * A + B ≠ 0 := by
  by_cases hA : A = 0
  · refine ⟨∅, fun l _ => ?_⟩
    rcases h with h | h
    · exact absurd hA h
    · simpa [hA] using h
  · refine ⟨{-B / A}, fun l hl h0 => hl (Finset.mem_singleton.2 ?_)⟩
    field_simp; linarith

theorem wv_bad {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x) (v : ℝ³) :
    ∃ S : Finset ℝ, ∀ l ∉ S, v ≠ 0 →
      (⟪v, x 6 - x 3⟫ ≠ 0 ∨ ⟪v, l • (x 4 - x 3) + (x 2 - x 3)⟫ ≠ 0) := by
  by_cases hu : ⟪v, x 6 - x 3⟫ = 0
  · by_cases hv : v = 0
    · exact ⟨∅, fun l _ h => absurd hv h⟩
    · have hAB : ⟪v, x 4 - x 3⟫ ≠ 0 ∨ ⟪v, x 2 - x 3⟫ ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hv (eq_zero_of_perp_edgeFrame F (F₁ := 7) (F₂ := 8) (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
          (fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hu hn.1 hn.2)
      obtain ⟨S, hS⟩ := lin_bad _ _ hAB
      refine ⟨S, fun l hl _ => Or.inr ?_⟩
      rw [inner_add_right, real_inner_smul_right]; exact hS l hl
  · exact ⟨∅, fun _ _ _ => Or.inl hu⟩

theorem exists_pos_off (S : Finset ℝ) : ∃ l : ℝ, 0 < l ∧ l ∉ S := by
  obtain ⟨l, hl⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff S.finite_toSet).nonempty
  exact ⟨l, hl.1, hl.2⟩

theorem exists_l_lin (S : Finset ℝ) (A B : ℝ) (h : A < 0 ∨ B < 0) :
    ∃ l : ℝ, 0 < l ∧ l ∉ S ∧ l * A + B < 0 := by
  by_cases hA : A < 0
  · set t := -B / A with ht
    have htA : t * A = -B := by rw [ht, div_mul_cancel₀ _ hA.ne]
    obtain ⟨l, hl⟩ := ((Set.Ioi_infinite (max 0 t)).sdiff S.finite_toSet).nonempty
    have hl1 : max 0 t < l := hl.1
    refine ⟨l, lt_of_le_of_lt (le_max_left _ _) hl1, hl.2, ?_⟩
    have h2 : t < l := lt_of_le_of_lt (le_max_right _ _) hl1
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 h2 |>.trans_le le_rfl) hA]
  · have hB : B < 0 := h.resolve_left hA
    push Not at hA
    have hA1 : 0 < A + 1 := by linarith
    obtain ⟨l, hl⟩ := ((Set.Ioo_infinite (show (0 : ℝ) < -B / (A + 1) from
      div_pos (by linarith) hA1)).sdiff S.finite_toSet).nonempty
    refine ⟨l, hl.1.1, hl.2, ?_⟩
    have h1 : l * (A + 1) < -B := (lt_div_iff₀ hA1).1 hl.1.2
    nlinarith [hl.1.1]

/-! ### Closers at a concrete tilt -/

theorem go36e {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x) (l ε : ℝ)
    (hcell : CellAt F UBand36 DnBand36 (tilt36 x l ε))
    (hW : ∀ a b : ZMod 4, Wv (x (cBand36 (a + 1)) - x (cBand36 a)) (x (cBand36 b) - x (cBand36 a)) ≠ 0 →
      ⟪Wv (x (cBand36 (a + 1)) - x (cBand36 a)) (x (cBand36 b) - x (cBand36 a)), tilt36 x l ε⟫ ≠ 0)
    {a b d : ZMod 4} (hba : b ≠ a) (hba1 : b ≠ a + 1) (hda : d ≠ a) (hda1 : d ≠ a + 1) (hdb : d ≠ b)
    (hz : DepthSepZ (fun i => ⟪x (cBand36 i), tilt36 x l ε⟫) a b)
    (hok : (Phi36 x a b d (tilt36 x l ε) < 0 ∧ RimPos x cBand36 (tilt36 x l ε)) ∨
      (0 < Phi36 x a b d (tilt36 x l ε) ∧ RimNeg x cBand36 (tilt36 x l ε))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hcb : cBand36 b ≠ cBand36 a := fun h => hba (inj_cBand36 h)
  have hcb1 : cBand36 b ≠ cBand36 (a + 1) := fun h => hba1 (inj_cBand36 h)
  have hpp : ParPairAt (fun i => x (cBand36 i)) (tilt36 x l ε) a b := by
    refine parPairAt_of_det_sign hba hba1 hda hda1 hdb ?_
    rcases hok with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
    · exact Or.inr ⟨h1 a (cBand36 b) hcb hcb1, h2⟩
  have hW0 : Wv (x (cBand36 (a + 1)) - x (cBand36 a)) (x (cBand36 b) - x (cBand36 a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt 4 _ (by omega) (fun i => x (cBand36 i)) _ a b hpp
  exact isRupert_of_cellAt_depthSep_torque F hx (k := 4) (by norm_num) inj_cBand36 cyc_cBand36 hcell
    (depthSepAt_of hpp hz) (hW a b hW0)

theorem go63e {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x) (l ε : ℝ)
    (hcell : CellAt F UBand63 DnBand63 (tilt63 x l ε))
    (hW : ∀ a b : ZMod 4, Wv (x (cBand63 (a + 1)) - x (cBand63 a)) (x (cBand63 b) - x (cBand63 a)) ≠ 0 →
      ⟪Wv (x (cBand63 (a + 1)) - x (cBand63 a)) (x (cBand63 b) - x (cBand63 a)), tilt63 x l ε⟫ ≠ 0)
    {a b d : ZMod 4} (hba : b ≠ a) (hba1 : b ≠ a + 1) (hda : d ≠ a) (hda1 : d ≠ a + 1) (hdb : d ≠ b)
    (hz : DepthSepZ (fun i => ⟪x (cBand63 i), tilt63 x l ε⟫) a b)
    (hok : (Phi63 x a b d (tilt63 x l ε) < 0 ∧ RimPos x cBand63 (tilt63 x l ε)) ∨
      (0 < Phi63 x a b d (tilt63 x l ε) ∧ RimNeg x cBand63 (tilt63 x l ε))) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hcb : cBand63 b ≠ cBand63 a := fun h => hba (inj_cBand63 h)
  have hcb1 : cBand63 b ≠ cBand63 (a + 1) := fun h => hba1 (inj_cBand63 h)
  have hpp : ParPairAt (fun i => x (cBand63 i)) (tilt63 x l ε) a b := by
    refine parPairAt_of_det_sign hba hba1 hda hda1 hdb ?_
    rcases hok with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
    · exact Or.inr ⟨h1 a (cBand63 b) hcb hcb1, h2⟩
  have hW0 : Wv (x (cBand63 (a + 1)) - x (cBand63 a)) (x (cBand63 b) - x (cBand63 a)) ≠ 0 :=
    @Wv_ne_zero_of_parPairAt 4 _ (by omega) (fun i => x (cBand63 i)) _ a b hpp
  exact isRupert_of_cellAt_depthSep_torque F hx (k := 4) (by norm_num) inj_cBand63 cyc_cBand63 hcell
    (depthSepAt_of hpp hz) (hW a b hW0)

/-- Conversion of the `pair_at` depth families to the depths at the views. -/
theorem d36_of {x : Fin 7 → ℝ³} {v : ℝ³} {a b : ZMod 4}
    (h : DepthSepZ (z4 ⟪x 0, v⟫ ⟪x 2, v⟫ ⟪x 6, v⟫ ⟪x 4, v⟫) a b) :
    DepthSepZ (fun i => ⟪x (cBand36 i), v⟫) a b := by
  have heq : (fun i => ⟪x (cBand36 i), v⟫) = z4 ⟪x 0, v⟫ ⟪x 2, v⟫ ⟪x 6, v⟫ ⟪x 4, v⟫ := by
    ext i; fin_cases i <;> rfl
  rw [heq]; exact h

theorem d63_of {x : Fin 7 → ℝ³} {v : ℝ³} {a b : ZMod 4}
    (h : DepthSepZ (z4 ⟪x 0, -v⟫ ⟪x 2, -v⟫ ⟪x 3, -v⟫ ⟪x 4, -v⟫) a b) :
    DepthSepZ (fun i => ⟪x (cBand63 i), v⟫) a b := by
  have heq : (fun i => ⟪x (cBand63 i), -v⟫) = z4 ⟪x 0, -v⟫ ⟪x 2, -v⟫ ⟪x 3, -v⟫ ⟪x 4, -v⟫ := by
    ext i; fin_cases i <;> rfl
  rw [← heq] at h
  have := ds_neg_of (p := fun i => x (cBand63 i)) (u := -v) (a := a) (b := b) h
  simpa using this



/-! ### Assembly (S526) -/

lemma band_rim_signs' {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {c : ZMod 4 → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD T24.SAT.s0x_S24 c U Dn) {u d : ℝ³}
    (hcell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F U Dn (u + ε • d)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        0 < det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d)) ∨
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i q, q ≠ c i → q ≠ c (i + 1) →
        det3 (x (c (i + 1)) - x (c i)) (x q - x (c i)) (u + ε • d) < 0) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨ε₀, hC₀, _⟩ := (hcell.and self_mem_nhdsWithin).exists
  have hc20 : c 2 ≠ c 0 := fun h => absurd (hc h) (by decide)
  have hc21 : c 2 ≠ c 1 := fun h => absurd (hc h) (by decide)
  rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC₀ with hp₀ | hn₀
  · left
    refine hcell.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exact hp
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        have hseg : CellAt F U Dn ((1 - t) • (u + ε₀ • d) + t • (u + ε • d)) := by
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.1 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.1 k hk]
              · exact add_pos (mul_pos h1t_pos (hC₀.1 k hk)) (mul_pos ht_pos (hC.1 k hk))
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.2 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.2 k hk]
              · exact add_neg (mul_neg_of_pos_of_neg h1t_pos (hC₀.2 k hk))
                  (mul_neg_of_pos_of_neg ht_pos (hC.2 k hk))
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hseg with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : 0 < ψ 0 := by simpa [ψ] using hp₀ 0 (c 2) hc20 hc21
      have hψ1 : ψ 1 < 0 := by simpa [ψ] using hn 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ1.le, hψ0.le⟩
      exact hψ_ne t ht hft
  · right
    refine hcell.mono fun ε hC => ?_
    rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hC with hp | hn
    · exfalso
      let ψ : ℝ → ℝ := fun t =>
        det3 (x (c 1) - x (c 0)) (x (c 2) - x (c 0)) ((1 - t) • (u + ε₀ • d) + t • (u + ε • d))
      have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := fun t ht => by
        have hseg : CellAt F U Dn ((1 - t) • (u + ε₀ • d) + t • (u + ε • d)) := by
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.1 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.1 k hk]
              · exact add_pos (mul_pos h1t_pos (hC₀.1 k hk)) (mul_pos ht_pos (hC.1 k hk))
          · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · simp [hC₀.2 k hk]
            · rcases eq_or_lt_of_le h1t with _ | h1t_pos
              · have : t = 1 := by linarith
                subst this; simp [hC.2 k hk]
              · exact add_neg (mul_neg_of_pos_of_neg h1t_pos (hC₀.2 k hk))
                  (mul_neg_of_pos_of_neg ht_pos (hC.2 k hk))
        rcases cell_rim_dets (by norm_num : 3 ≤ 4) F hx hc hcyc hseg with hp' | hn'
        · exact (hp' 0 (c 2) hc20 hc21).ne'
        · exact (hn' 0 (c 2) hc20 hc21).ne
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
        dsimp [ψ]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      have hψ0 : ψ 0 < 0 := by simpa [ψ] using hn₀ 0 (c 2) hc20 hc21
      have hψ1 : 0 < ψ 1 := by simpa [ψ] using hp 0 (c 2) hc20 hc21
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont ⟨hψ0.le, hψ1.le⟩
      exact hψ_ne t ht hft
    · exact hn



/-- The residual triple tie: `u = x 6 - x 3` is normal to the plane of `x 0, x 2, x 4`, and `x 0` is
weakly highest of `{0, 2, 4}` for every tilt `l (x 4 - x 3) + (x 2 - x 3)`, `l > 0`. -/
def BandTriple (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0 - x 2, x 6 - x 3⟫ = 0 ∧ ⟪x 0 - x 4, x 6 - x 3⟫ = 0 ∧
  0 ≤ ⟪x 0 - x 2, x 4 - x 3⟫ ∧ 0 ≤ ⟪x 0 - x 2, x 2 - x 3⟫ ∧
  0 ≤ ⟪x 0 - x 4, x 4 - x 3⟫ ∧ 0 ≤ ⟪x 0 - x 4, x 2 - x 3⟫

noncomputable def W36 (x : Fin 7 → ℝ³) (a b : ZMod 4) : ℝ³ :=
  Wv (x (cBand36 (a + 1)) - x (cBand36 a)) (x (cBand36 b) - x (cBand36 a))
noncomputable def W63 (x : Fin 7 → ℝ³) (a b : ZMod 4) : ℝ³ :=
  Wv (x (cBand63 (a + 1)) - x (cBand63 a)) (x (cBand63 b) - x (cBand63 a))

theorem ff_sub (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) :
    ff x l i - ff x l j = ⟪x (idx5 i) - x (idx5 j), l • (x 4 - x 3) + (x 2 - x 3)⟫ := by
  simp only [ff, inner_sub_left]

theorem ff_lin (x : Fin 7 → ℝ³) (l : ℝ) (i j : Fin 5) :
    ff x l i - ff x l j =
      l * ⟪x (idx5 i) - x (idx5 j), x 4 - x 3⟫ + ⟪x (idx5 i) - x (idx5 j), x 2 - x 3⟫ := by
  rw [ff_sub, inner_add_right, real_inner_smul_right]

theorem zz_sub (x : Fin 7 → ℝ³) (i j : Fin 5) :
    zz x i - zz x j = ⟪x (idx5 i) - x (idx5 j), x 6 - x 3⟫ := by
  simp only [zz, inner_sub_left]

theorem idx5_inj : Function.Injective idx5 := by decide

theorem exists_l_good {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x) (hnr : ¬ BandTriple x) :
    ∃ l : ℝ, 0 < l ∧
      (∀ i j : Fin 5, i ≠ j → zz x i = zz x j → ff x l i ≠ ff x l j) ∧
      (zz x 0 = zz x 1 → zz x 0 = zz x 3 → ff x l 0 < ff x l 1 ∨ ff x l 0 < ff x l 3) ∧
      (∀ a b : ZMod 4, W36 x a b ≠ 0 →
        ⟪W36 x a b, x 6 - x 3⟫ ≠ 0 ∨ ⟪W36 x a b, l • (x 4 - x 3) + (x 2 - x 3)⟫ ≠ 0) ∧
      (∀ a b : ZMod 4, W63 x a b ≠ 0 →
        ⟪W63 x a b, x 3 - x 6⟫ ≠ 0 ∨ ⟪W63 x a b, l • (x 4 - x 6) + (x 2 - x 6)⟫ ≠ 0) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  choose Sf hSf using wv_bad F
  let S : Finset ℝ :=
    (Finset.univ.biUnion fun p : Fin 5 × Fin 5 => Sf (x (idx5 p.1) - x (idx5 p.2))) ∪
    (Finset.univ.biUnion fun p : ZMod 4 × ZMod 4 => Sf (W36 x p.1 p.2)) ∪
    (Finset.univ.biUnion fun p : ZMod 4 × ZMod 4 => Sf (W63 x p.1 p.2))
  have hl_trip : ∃ l : ℝ, 0 < l ∧ l ∉ S ∧
      (zz x 0 = zz x 1 → zz x 0 = zz x 3 → ff x l 0 < ff x l 1 ∨ ff x l 0 < ff x l 3) := by
    by_cases ht : zz x 0 = zz x 1 ∧ zz x 0 = zz x 3
    · have e1 : ⟪x 0 - x 2, x 6 - x 3⟫ = 0 := by
        have := zz_sub x 0 1; rw [ht.1, sub_self] at this; exact this.symm
      have e2 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0 := by
        have := zz_sub x 0 3; rw [ht.2, sub_self] at this; exact this.symm
      have hneg : (⟪x 0 - x 2, x 4 - x 3⟫ < 0 ∨ ⟪x 0 - x 2, x 2 - x 3⟫ < 0) ∨
          (⟪x 0 - x 4, x 4 - x 3⟫ < 0 ∨ ⟪x 0 - x 4, x 2 - x 3⟫ < 0) := by
        by_contra hc
        push Not at hc
        exact hnr ⟨e1, e2, hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩
      rcases hneg with h | h
      · obtain ⟨l, hl, hlS, hlt⟩ := exists_l_lin S _ _ h
        refine ⟨l, hl, hlS, fun _ _ => Or.inl ?_⟩
        have h01 : ff x l 0 - ff x l 1 < 0 := by rw [ff_lin]; simpa [idx5] using hlt
        linarith
      · obtain ⟨l, hl, hlS, hlt⟩ := exists_l_lin S _ _ h
        refine ⟨l, hl, hlS, fun _ _ => Or.inr ?_⟩
        have h01 : ff x l 0 - ff x l 3 < 0 := by rw [ff_lin]; simpa [idx5] using hlt
        linarith
    · obtain ⟨l, hl, hlS⟩ := exists_pos_off S
      exact ⟨l, hl, hlS, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  obtain ⟨l, hl, hlS, htrip⟩ := hl_trip
  have hv : ∀ v, l ∉ Sf v → v ≠ 0 →
      ⟪v, x 6 - x 3⟫ ≠ 0 ∨ ⟪v, l • (x 4 - x 3) + (x 2 - x 3)⟫ ≠ 0 := fun v hv => hSf v l hv
  simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at hlS
  obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hlS
  refine ⟨l, hl, ?_, htrip, ?_, ?_⟩
  · intro i j hij hz
    have hv0 : x (idx5 i) - x (idx5 j) ≠ 0 := by
      intro h0
      have : idx5 i = idx5 j := hx (sub_eq_zero.1 h0)
      exact hij (idx5_inj this)
    have := hv _ (hS1 (i, j)) hv0
    have hz' : ⟪x (idx5 i) - x (idx5 j), x 6 - x 3⟫ = 0 := by rw [← zz_sub, hz, sub_self]
    rcases this with h | h
    · exact absurd hz' h
    · intro hf
      apply h; rw [← ff_sub, hf, sub_self]
  · intro a b hW
    exact hv _ (hS2 (a, b)) hW
  · intro a b hW
    rcases hv _ (hS3 (a, b)) hW with h | h
    · left
      rw [show x 3 - x 6 = -(x 6 - x 3) by abel, inner_neg_right]; exact neg_ne_zero.2 h
    · by_cases h0 : ⟪W63 x a b, x 6 - x 3⟫ = 0
      · right
        have e : l • (x 4 - x 6) + (x 2 - x 6) =
            (l • (x 4 - x 3) + (x 2 - x 3)) - (l + 1) • (x 6 - x 3) := by
          simp only [add_smul, smul_sub, one_smul]; abel
        rw [e, inner_sub_right, real_inner_smul_right, h0, mul_zero, sub_zero]; exact h
      · left
        rw [show x 3 - x 6 = -(x 6 - x 3) by abel, inner_neg_right]; exact neg_ne_zero.2 h0

theorem ev_ne_lin (h m : ℝ) (H : h ≠ 0 ∨ m ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h + ε * m ≠ 0 := by
  by_cases h0 : h = 0
  · have hm : m ≠ 0 := H.resolve_left (not_not.2 h0)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [h0, zero_add]; exact mul_ne_zero hε'.ne' hm
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · filter_upwards [ev_lin_neg (h := h) (m := m) (Or.inl hn)] with ε hε using hε.ne
    · filter_upwards [ev_lin_pos (h := h) (m := m) (Or.inl hp)] with ε hε using hε.ne'

theorem ev_W (W' : ZMod 4 → ZMod 4 → ℝ³) (u d : ℝ³)
    (H : ∀ a b : ZMod 4, W' a b ≠ 0 → ⟪W' a b, u⟫ ≠ 0 ∨ ⟪W' a b, d⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : ZMod 4, W' a b ≠ 0 → ⟪W' a b, u + ε • d⟫ ≠ 0 := by
  refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
  by_cases hW : W' a b = 0
  · exact Filter.Eventually.of_forall fun _ h => absurd hW h
  · filter_upwards [ev_ne_lin ⟪W' a b, u⟫ ⟪W' a b, d⟫ (H a b hW)] with ε hε _
    rw [inner_add_right, real_inner_smul_right]; exact hε

set_option maxHeartbeats 8000000 in
theorem isRupert_band_ties' {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 6 - x 3⟫)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (ho1 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det < 0)
    (ho2 : 0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det)
    (ho3 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det)
    (ho4 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2]).det)
    (ho5 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det)
    (hnr : ¬ BandTriple x) :
    IsRupert (univ.image x) := by
  have hpierce := band_hpierce_of_det' F ho1 ho2 ho3 ho4 ho5
  let u : ℝ³ := x 6 - x 3
  obtain ⟨hRo5, hRo3⟩ := band_xsigns F ho1 ho3 ho5
  have hRne : R36 x ≠ 0 := by
    intro h0; rw [h0] at hRo5; simp at hRo5
  have hR : det3 (x 2 - x 0) (x 6 - x 0) u ≠ 0 := hRne
  have ho5ne : o5 x ≠ 0 := by
    intro h0; rw [h0] at hRo5; simp at hRo5
  have hp : 0 < o5 x * o3 x := by
    have hR2 : 0 < R36 x ^ 2 := by positivity
    by_contra hn; push Not at hn
    nlinarith [mul_pos_of_neg_of_neg hRo5 hRo3, mul_nonpos_of_nonneg_of_nonpos hR2.le hn]
  have hE1 := sign_split (b1 x) (o5 x) ho5ne
  have hE2 := sign_split (b2 x) (o5 x) ho5ne
  let z : Fin 7 → ℝ := fun i => ⟪x i, u⟫
  have hz36 : z 3 < z 6 := by
    have h0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h =>
        absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 6) (a₂ := 3) h) (by decide))))
    dsimp [z, u]; rw [inner_sub_left] at h0; linarith
  have hU36 : ∀ t ∈ UBand36, 0 < ⟪F.N t, x 6 - x 3⟫ := by
    intro t ht; fin_cases t <;> simp [UBand36] at ht <;> dsimp
    · exact hA
    · rw [F.inner_sub, F.zero 1 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 1 3 (by decide))
    · rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 3 (by decide))
    · rw [F.inner_sub, F.zero 5 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 5 3 (by decide))
  have hD36 : ∀ t ∈ DnBand36, t ≠ 7 → t ≠ 8 → ⟪F.N t, x 6 - x 3⟫ < 0 := by
    intro t ht h7 h8; fin_cases t <;> simp [DnBand36] at ht <;> dsimp
    · exact hC
    · rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
    · rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]; exact F.neg 6 6 (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8
  have hU63 : ∀ t ∈ UBand63, 0 < ⟪F.N t, x 3 - x 6⟫ := by
    intro t ht; fin_cases t <;> simp [UBand63] at ht <;> dsimp
    · have heq : ⟪F.N 2, x 3 - x 6⟫ = -⟪F.N 2, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_pos.mpr hC
    · rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 6 (by decide))
    · rw [F.inner_sub, F.zero 6 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 6 (by decide))
  have hD63 : ∀ t ∈ DnBand63, t ≠ 7 → t ≠ 8 → ⟪F.N t, x 3 - x 6⟫ < 0 := by
    intro t ht h7 h8; fin_cases t <;> simp [DnBand63] at ht <;> dsimp
    · have heq : ⟪F.N 0, x 3 - x 6⟫ = -⟪F.N 0, x 6 - x 3⟫ := by rw [← inner_neg_right]; simp
      rw [heq]; exact neg_lt_zero.mpr hA
    · rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
    · rw [F.inner_sub, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
    · rw [F.inner_sub, F.zero 5 6 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8
  have hcell36 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F UBand36 DnBand36 ((x 6 - x 3) + ε • (l • (x 4 - x 3) + (x 2 - x 3))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU36 t ht)) (fun t ht => ?_)
    by_cases h7 : t = 7
    · subst h7; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 2 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h8 : t = 8
      · subst h8; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 4 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD36 t ht h7 h8)
  have hcell63 : ∀ l : ℝ, 0 < l →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), CellAt F UBand63 DnBand63 ((x 3 - x 6) + ε • (l • (x 4 - x 6) + (x 2 - x 6))) := by
    intro l hl
    refine ev_cellAt_tilt F (fun t ht => Or.inl (hU63 t ht)) (fun t ht => ?_)
    by_cases h7 : t = 7
    · subst h7; refine Or.inr ⟨?_, evTilt_back₁ F (by decide) (by decide) 2 hl⟩
      rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
    · by_cases h8 : t = 8
      · subst h8; refine Or.inr ⟨?_, evTilt_back₂ F (by decide) 4 (by decide) hl.le⟩
        rw [F.inner_sub, F.zero _ _ (by decide), F.zero _ _ (by decide), sub_zero]
      · exact Or.inl (hD63 t ht h7 h8)
  obtain ⟨l, hl, hties, htrip, hW36l, hW63l⟩ := exists_l_good F hnr
  have h36 : zz x 2 < zz x 4 := hz36
  have hsign36 := band_rim_signs' F inj_cBand36 cyc_cBand36 (hcell36 l hl)
  have hsign63 := band_rim_signs' F inj_cBand63 cyc_cBand63 (hcell63 l hl)
  have hW36ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : ZMod 4, W36 x a b ≠ 0 →
      ⟪W36 x a b, tilt36 x l ε⟫ ≠ 0 :=
    ev_W (W36 x) _ _ hW36l
  have hW63ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : ZMod 4, W63 x a b ≠ 0 →
      ⟪W63 x a b, tilt63 x l ε⟫ ≠ 0 :=
    ev_W (W63 x) _ _ hW63l
  have htend_ge0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (u + ε • d)) → 0 ≤ det3 a b u := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0 : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (u + ε • d) < 0) → det3 a b u ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b u)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_ge0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 a b (-u + ε • d)) → 0 ≤ det3 a b (-u) := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ge_of_tendsto hlim (hev.mono fun _ h => h.le)
  have htend_le0_neg : ∀ {a b d : ℝ³},
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 a b (-u + ε • d) < 0) → det3 a b (-u) ≤ 0 := by
    intro a b d hev
    have hcont : Continuous (fun ε : ℝ => det3 a b (-u + ε • d)) := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => det3 a b (-u + ε • d)) (𝓝[>] (0 : ℝ)) (𝓝 (det3 a b (-u))) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact le_of_tendsto hlim (hev.mono fun _ h => h.le)
  have hd_neg_u : x 3 - x 6 = -u := by dsimp [u]; abel
  have z01 : (0 + 1 : ZMod 4) = 1 := by decide
  have z11 : (1 + 1 : ZMod 4) = 2 := by decide
  have z21 : (2 + 1 : ZMod 4) = 3 := by decide
  have z31 : (3 + 1 : ZMod 4) = 0 := by decide
  rcases hsign36 with hr36 | hr36 <;> rcases hsign63 with hr63 | hr63
  · exfalso
    have h36_6 := htend_ge0 (hr36.mono fun _ h => h 0 6 (by decide) (by decide))
    have h63_3 := htend_ge0_neg (by
      rw [← hd_neg_u]; exact hr63.mono fun _ h => h 0 3 (by decide) (by decide))
    change 0 ≤ det3 (x 2 - x 0) (x 6 - x 0) u at h36_6
    change 0 ≤ det3 (x 2 - x 0) (x 3 - x 0) (-u) at h63_3
    have heq6 : det3 (x 2 - x 0) (x 6 - x 0) u = -det3 (x 2 - x 0) (x 3 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    exact hR (le_antisymm (by linarith) h36_6)
  · -- hsign36 > 0, hsign63 < 0
    rcases hE1 with hs1_neg | hs1_pos <;>
      rcases hE2 with hs2_neg | hs2_pos
    · -- P4, hs1 neg, hs2 neg
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrp36, hrn63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_neg x hs1_neg l).and ((f36B_neg x hs2_neg l hl).and
          ((f63A_hn x hp hs1_neg l).and ((f63B_hn x hp hs2_neg l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP4 fin_P4 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
      · simp only [LP4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
    · -- P3, hs1 neg, hs2 pos
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrp36, hrn63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_neg x hs1_neg l).and ((f36B_pos x hs2_pos l hl).and
          ((f63A_hn x hp hs1_neg l).and ((f63B_hp x hp hs2_pos l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP3 fin_P3 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
      · simp only [LP3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
    · -- P1, hs1 pos, hs2 neg
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrp36, hrn63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_pos x hs1_pos l).and ((f36B_neg x hs2_neg l hl).and
          ((f63A_hp x hp hs1_pos l).and ((f63B_hn x hp hs2_neg l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP1 fin_P1 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
      · simp only [LP1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
    · -- P2, hs1 pos, hs2 pos
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrp36, hrn63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_pos x hs1_pos l).and ((f36B_pos x hs2_pos l hl).and
          ((f63A_hp x hp hs1_pos l).and ((f63B_hp x hp hs2_pos l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP2 fin_P2 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrp36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inl ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrp36⟩)
      · simp only [LP2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrn63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inr ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrn63⟩)
  · -- hsign36 < 0, hsign63 > 0
    rcases hE1 with hs1_neg | hs1_pos <;>
      rcases hE2 with hs2_neg | hs2_pos
    · -- P2, hs1 neg, hs2 neg
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrn36, hrp63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_neg x hs1_neg l).and ((f36B_neg x hs2_neg l hl).and
          ((f63A_hn x hp hs1_neg l).and ((f63B_hn x hp hs2_neg l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP2 fin_P2 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
      · simp only [LP2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
    · -- P1, hs1 neg, hs2 pos
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrn36, hrp63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_neg x hs1_neg l).and ((f36B_pos x hs2_pos l hl).and
          ((f63A_hn x hp hs1_neg l).and ((f63B_hp x hp hs2_pos l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP1 fin_P1 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
      · simp only [LP1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 0) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
    · -- P3, hs1 pos, hs2 neg
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrn36, hrp63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_pos x hs1_pos l).and ((f36B_neg x hs2_neg l hl).and
          ((f63A_hp x hp hs1_pos l).and ((f63B_hn x hp hs2_neg l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP3 fin_P3 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
      · simp only [LP3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 0) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
    · -- P4, hs1 pos, hs2 pos
      obtain ⟨ε, hc36, hc63, hlex, hW36, hW63, fA, fB, gA, gB, hrn36, hrp63⟩ :=
        ((hcell36 l hl).and ((hcell63 l hl).and ((ev_lexOK x l).and (hW36ev.and (hW63ev.and
          ((f36A_pos x hs1_pos l).and ((f36B_pos x hs2_pos l hl).and
          ((f63A_hp x hp hs1_pos l).and ((f63B_hp x hp hs2_pos l hl).and (hr36.and hr63)))))))))).exists
      rcases pair_at LP4 fin_P4 hpierce h36 hties htrip hlex with ⟨⟨a, b⟩, hp', hds⟩ | ⟨⟨a, b⟩, hp', hds⟩
      · simp only [LP4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go36e F l ε hc36 hW36 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fA, hrn36⟩)
        · exact go36e F l ε hc36 hW36 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d36_of hds)
            (Or.inr ⟨by simpa [cBand36, z01, z11, z21, z31, Phi36, tilt36, r36a x, r36b x, r36c x, r36d x, r36e x, r36f x] using fB, hrn36⟩)
      · simp only [LP4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact go63e F l ε hc63 hW63 (a := 0) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 1) (b := 3) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 2) (b := 1) (d := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gA, hrp63⟩)
        · exact go63e F l ε hc63 hW63 (a := 3) (b := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (d63_of hds)
            (Or.inl ⟨by simpa [cBand63, z01, z11, z21, z31, Phi63, tilt63, r63a x, r63b x, r63c x, r63d x, r63e x, r63f x] using gB, hrp63⟩)
  · exfalso
    have h36_6 := htend_le0 (hr36.mono fun _ h => h 0 6 (by decide) (by decide))
    have h63_3 := htend_le0_neg (by
      rw [← hd_neg_u]; exact hr63.mono fun _ h => h 0 3 (by decide) (by decide))
    change det3 (x 2 - x 0) (x 6 - x 0) u ≤ 0 at h36_6
    change det3 (x 2 - x 0) (x 3 - x 0) (-u) ≤ 0 at h63_3
    have heq6 : det3 (x 2 - x 0) (x 6 - x 0) u = -det3 (x 2 - x 0) (x 3 - x 0) (-u) := by
      simp only [det3_expand, PiLp.sub_apply, PiLp.neg_apply, u]; ring
    exact hR (le_antisymm h36_6 (by linarith))

/-- **Band closer on the tail, depth ties and `hs1 = 0`, `hs2 = 0` allowed**: only the residual
triple tie `BandTriple` is excluded. -/
theorem isRupert_band_ties {x : Fin 7 → ℝ³} {F : S0xFac 9 T24.SAT.s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t)
    (hA : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (hC : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hnr : ¬ BandTriple x) :
    IsRupert (univ.image x) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := flipped_signs C.facts C.hq1
  refine isRupert_band_ties' F ?_ hC o1 o2 o3 o4 o5 hnr
  have : ⟪F.N 0, x 6 - x 3⟫ = -⟪F.N 0, x 3 - x 6⟫ := by
    rw [← inner_neg_right]; simp
  rw [this]; exact neg_pos.mpr hA

/-- Class B core, band, residual triple tie. -/
def TailBandTripleOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      ⟪F.N 2, x 6 - x 3⟫ < 0 → BandTriple x → IsRupert (univ.image x)

theorem tailBandDepthTie_of (h : TailBandTripleOpen) : TailBandDepthTieOpen := by
  intro x F s t hdom hT hr hL hC _
  by_cases hb : BandTriple x
  · exact h x F s t hdom hT hr hL hC hb
  · exact isRupert_band_ties (tailCtx_of hdom hT) hr hC hb

end Minimality.TailBandTriple
