module

public import MathlibSubset
public import Minimality.Thm73
public import Minimality.Tilt

@[expose] public section

/-!
# The lexicographic cell certificate

Theorem 24.1 in lexicographic form (`LexCell`): at a base view `u₀` and a tilt `v`, a cycle `x` of the points whose
first-order tilt tests (`TiltSign`, Lemma 8.0) all pass and whose lexicographic depths `(⟪x i, u₀⟫, ⟪x i, v⟫)` are
distinct with one peak.  It needs no hypothesis at `u₀` about horizontal double normals, and ties of the depths at
`u₀` are broken by the tilt.  `isRupert_of_lexCell`: a lex cell makes the solid Rupert.
(The generic part of the former type 08 chain, 2026-12-23.)
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality

/-- Strict lexicographic order on (depth at the base view, depth along the tilt). -/
def LexLt (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

open Classical in
/-- **Lexicographic cyclic unimodality**: the pairs `(z i, w i)` are distinct and exactly one is a lex peak. -/
noncomputable def LexUni {k : ℕ} [NeZero k] (z w : ZMod k → ℝ) : Prop :=
  (∀ i j, z i = z j → w i = w j → i = j) ∧
    (Finset.univ.filter (fun i : ZMod k => LexLt (z (i - 1), w (i - 1)) (z i, w i) ∧
      LexLt (z (i + 1), w (i + 1)) (z i, w i))).card = 1

/-- **Lex cell** at the base view `u₀` with tilt `v`: the cycle `x` (points of `V`) passes every first-order tilt test
of Lemma 8.0 (convex, ccw, every other point strictly inside, for all small `ε > 0` at `u₀ + ε v`), and its
lexicographic depths are cyclically unimodal. -/
def LexCell (V : Finset ℝ³) (u₀ v : ℝ³) {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) : Prop :=
  3 ≤ k ∧ (∀ i, x i ∈ V) ∧
    (∀ i j, j ≠ i → j ≠ i + 1 → TiltSign (x (i + 1) - x i) (x j - x i) u₀ v) ∧
    (∀ y ∈ V, (∀ j, y ≠ x j) → ∀ i, TiltSign (x (i + 1) - x i) (y - x i) u₀ v) ∧
    LexUni (fun i => ⟪x i, u₀⟫) (fun i => ⟪x i, v⟫)

/-- Some lex cell at the base view `u₀`. -/
def HasLexCellAt (V : Finset ℝ³) (u₀ : ℝ³) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (x : ZMod k → ℝ³) (v : ℝ³), LexCell V u₀ v x

/-- Some lex cell at some base view (numerically: at `ℓ`, at an edge direction `x - y` or at a face normal). -/
def HasLexCell (V : Finset ℝ³) : Prop := ∃ u₀ : ℝ³, u₀ ≠ 0 ∧ HasLexCellAt V u₀

/-- Reversing the cycle preserves lex unimodality. -/
theorem lexUni_neg {k : ℕ} [NeZero k] {z w : ZMod k → ℝ} (h : LexUni z w) :
    LexUni (fun i => z (-i)) (fun i => w (-i)) := by
  classical
  refine ⟨fun i j h1 h2 => neg_injective (h.1 _ _ h1 h2), ?_⟩
  rw [← h.2]
  have key : ∀ i : ZMod k, (LexLt (z (-(i - 1)), w (-(i - 1))) (z (-i), w (-i)) ∧
      LexLt (z (-(i + 1)), w (-(i + 1))) (z (-i), w (-i))) ↔
      (LexLt (z (-i - 1), w (-i - 1)) (z (-i), w (-i)) ∧ LexLt (z (-i + 1), w (-i + 1)) (z (-i), w (-i))) := by
    intro i
    rw [show -(i - 1) = -i + 1 by ring, show -(i + 1) = -i - 1 by ring, and_comm]
  refine Finset.card_nbij' (fun i => -i) (fun i => -i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (key i).1 hi
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (key (-i)).2 (by simpa using hi)
  · intro i _; simp
  · intro i _; simp

/-- The lex-order open condition. -/
def LexQ {k : ℕ} (z w : ZMod k → ℝ) (z' : ZMod k → ℝ) : Prop :=
  ∀ i j, LexLt (z i, w i) (z j, w j) → z' i < z' j

theorem LexQ_open {k : ℕ} [NeZero k] (z w : ZMod k → ℝ) : IsOpen {z' | LexQ z w z'} := by
  classical
  have : Fintype (ZMod k) := ZMod.fintype k
  have : {z' : ZMod k → ℝ | LexQ z w z'} =
      ⋂ i, ⋂ j, {z' | LexLt (z i, w i) (z j, w j) → z' i < z' j} := by
    ext z'; simp [LexQ]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : LexLt (z i, w i) (z j, w j)
  · simp only [h, true_implies]
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [h]

private theorem LexQ_scale {k : ℕ} (z w : ZMod k → ℝ) (z' : ZMod k → ℝ) (c : ℝ) (hc : 0 < c)
    (h : LexQ z w z') : LexQ z w (fun i => c * z' i) :=
  fun i j hij => mul_lt_mul_of_pos_left (h i j hij) hc

private theorem LexQ_unimodal {k : ℕ} [NeZero k] (z w : ZMod k → ℝ) (hU : LexUni z w)
    (z' : ZMod k → ℝ) (hinj : Function.Injective z') (hQ : LexQ z w z') : IsCyclicUnimodal z' := by
  classical
  obtain ⟨hd, hcard⟩ := hU
  refine ⟨hinj, ?_⟩
  have key : ∀ i j, z' i < z' j ↔ LexLt (z i, w i) (z j, w j) := by
    intro i j
    refine ⟨fun h => ?_, hQ i j⟩
    by_contra hn
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    have hne' : ¬ (z i = z j ∧ w i = w j) := fun ⟨a, b⟩ => hne (hd i j a b)
    have : LexLt (z j, w j) (z i, w i) := by
      unfold LexLt at hn ⊢
      simp only at hn ⊢
      rcases lt_trichotomy (z j) (z i) with h1 | h1 | h1
      · exact Or.inl h1
      · rcases lt_trichotomy (w j) (w i) with h2 | h2 | h2
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (hd i j h1.symm h2.symm) hne
        · exact absurd (Or.inr ⟨h1.symm, h2⟩) hn
      · exact absurd (Or.inl h1) hn
    exact absurd (hQ j i this) (not_lt.2 h.le)
  convert hcard using 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]

theorem isRupert_of_lexCell (V : Finset ℝ³) (u₀ v : ℝ³) (hu₀ : u₀ ≠ 0) {k : ℕ} [NeZero k]
    (x : ZMod k → ℝ³) (h : LexCell V u₀ v x) : IsRupert V := by
  obtain ⟨hk, hxV, hcyc, hrest, hU⟩ := h
  refine isRupert_of_tilted_unimodal' V u₀ v hu₀ hk x hxV hcyc hrest
    (LexQ (fun i => ⟪x i, u₀⟫) (fun i => ⟪x i, v⟫)) (LexQ_open _ _)
    (fun z' c hc hz => LexQ_scale _ _ z' c hc hz) ?_
    (fun z' hinj hQ => LexQ_unimodal _ _ hU z' hinj hQ)
  have : ∀ i j : ZMod k, LexLt (⟪x i, u₀⟫, ⟪x i, v⟫) (⟪x j, u₀⟫, ⟪x j, v⟫) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x i, u₀ + ε • v⟫ < ⟪x j, u₀ + ε • v⟫ := by
    intro i j hij
    have hp : 0 < (⟪x j, u₀⟫ - ⟪x i, u₀⟫) ∨
        ((⟪x j, u₀⟫ - ⟪x i, u₀⟫) = 0 ∧ 0 < (⟪x j, v⟫ - ⟪x i, v⟫)) := by
      rcases hij with h | ⟨h1, h2⟩
      · exact Or.inl (by simp only at h; linarith)
      · exact Or.inr ⟨by simp only at h1; linarith, by simp only at h2; linarith⟩
    refine (eventually_pos_affine hp).mono fun ε h => ?_
    simp only [inner_add_right, real_inner_smul_right]
    linarith
  exact eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases hij : LexLt (⟪x i, u₀⟫, ⟪x i, v⟫) (⟪x j, u₀⟫, ⟪x j, v⟫)
    · exact (this i j hij).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hij

theorem isRupert_of_hasLexCell (V : Finset ℝ³) (h : HasLexCell V) : IsRupert V := by
  obtain ⟨u₀, hu₀, k, hk, x, v, hc⟩ := h
  exact isRupert_of_lexCell V u₀ v hu₀ x hc

end Minimality
