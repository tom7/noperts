module

public import Minimality.G13ViewA
public import Minimality.ViewA
public import Minimality.EdgeOrient24
public import Minimality.ChainTails13
public import Minimality.RDispatch24
public import Minimality.RimBridge24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13ViewA2: NoAlt / 5-rim / N6-dispatch extensions of view A (type-24 piece G13)
-/

namespace Minimality.G13ViewA2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.EdgeOrient24 Minimality.ViewA Minimality.G13ViewA

open Minimality.RimBridge24



/-! ### 2. Facts about view A copied from `G13ViewA` (private there) -/

private theorem x_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = x i - x 1 := by
    ext k
    simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
      Matrix.one_mulVec, PiLp.sub_apply]
  have e : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [← e]; exact hx_emb.symm

private theorem r0234_inj' : Function.Injective (![0, 2, 3, 4] : ZMod 4 → Fin 7) := by decide

private theorem r0234_a_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![0, 7, 8, 4] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r0234_b_mem' : ∀ i : ZMod 4,
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) i ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) ∧
    (![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4) ∈ s0x_S24 ((![2, 6, 3, 3] : ZMod 4 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r02534_inj : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) := by decide

private theorem r02534_a_mem : ∀ i : ZMod 5,
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i) ∧
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r02534_b_mem : ∀ i : ZMod 5,
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i) ∧
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈
      s0x_S24 ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Nonzero differences are visible: `x i - x j` is not invisible along view A. -/
theorem not_Z_diff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x)
    {i j : Fin 7} (hij : i ≠ j) : ¬ ZvA (uViewA x) (v1A x) (v2A x) (x i - x j) := by
  rintro ⟨h0, h1, h2⟩
  set w := x i - x j with hw
  have hu : uViewA x = omega4 x • (x 0 - x 1) + (x 2 - x 1) := rfl
  have hv : v1A x = -(x 0 - x 1) + omega4 x • (x 2 - x 1) := rfl
  have hv2 : v2A x = x 6 - x 1 := rfl
  rw [hu, inner_add_right, real_inner_smul_right] at h0
  rw [hv, inner_add_right, inner_neg_right, real_inner_smul_right] at h1
  rw [hv2] at h2
  have i0 : ⟪w, x 0 - x 1⟫ = 0 := by
    have : (omega4 x ^ 2 + 1) * ⟪w, x 0 - x 1⟫ = 0 := by linear_combination omega4 x * h0 - h1
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have i1 : ⟪w, x 2 - x 1⟫ = 0 := by rw [i0] at h0; linarith
  have hww : w = (frameY x 1 0 2 6 i 0 - frameY x 1 0 2 6 j 0) • (x 0 - x 1) +
      (frameY x 1 0 2 6 i 1 - frameY x 1 0 2 6 j 1) • (x 2 - x 1) +
      (frameY x 1 0 2 6 i 2 - frameY x 1 0 2 6 j 2) • (x 6 - x 1) := by
    have e3 := x_expand F i
    have e2 := x_expand F j
    calc w = (x i - x 1) - (x j - x 1) := by rw [hw]; abel
      _ = (frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
            frameY x 1 0 2 6 i 2 • (x 6 - x 1)) -
          (frameY x 1 0 2 6 j 0 • (x 0 - x 1) + frameY x 1 0 2 6 j 1 • (x 2 - x 1) +
            frameY x 1 0 2 6 j 2 • (x 6 - x 1)) := by rw [← e3, ← e2]
      _ = _ := by module
  have hw0 : ⟪w, w⟫ = 0 := by
    calc ⟪w, w⟫ = ⟪w, (frameY x 1 0 2 6 i 0 - frameY x 1 0 2 6 j 0) • (x 0 - x 1) +
        (frameY x 1 0 2 6 i 1 - frameY x 1 0 2 6 j 1) • (x 2 - x 1) +
        (frameY x 1 0 2 6 i 2 - frameY x 1 0 2 6 j 2) • (x 6 - x 1)⟫ := by rw [← hww]
      _ = 0 := by
        simp only [inner_add_right, real_inner_smul_right, i0, i1, h2]
        ring
  have : w = 0 := inner_self_eq_zero.mp hw0
  exact (Minimality.H24.SAT.inj_of_fac F).ne hij (sub_eq_zero.mp this)

/-- The normal of facet 6 is not orthogonal to all of `u, v1, v2`. -/
theorem N6_not_Z {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x) :
    ¬ ZvA (uViewA x) (v1A x) (v2A x) (F.N 6) := by
  rintro ⟨h0, h1, h2⟩
  set w := F.N 6 with hw
  have hu : uViewA x = omega4 x • (x 0 - x 1) + (x 2 - x 1) := rfl
  have hv : v1A x = -(x 0 - x 1) + omega4 x • (x 2 - x 1) := rfl
  rw [hu, inner_add_right, real_inner_smul_right] at h0
  rw [hv, inner_add_right, inner_neg_right, real_inner_smul_right] at h1
  have i0 : ⟪w, x 0 - x 1⟫ = 0 := by
    have : (omega4 x ^ 2 + 1) * ⟪w, x 0 - x 1⟫ = 0 := by linear_combination omega4 x * h0 - h1
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have i1 : ⟪w, x 2 - x 1⟫ = 0 := by rw [i0] at h0; linarith
  rw [hw, F.inner_sub 6 2 1, F.zero 6 2 (by decide)] at i1
  have := F.neg 6 1 (by decide)
  linarith

/-! ### 3. Lexicographic order on heights -/

/-- Lexicographic height key of a point along the view `(u, v1, v2)`. -/
noncomputable def zl (u v1 v2 p : ℝ³) : Lex (ℝ × Lex (ℝ × ℝ)) := toLex (⟪p, u⟫, toLex (⟪p, v1⟫, ⟪p, v2⟫))

theorem LPv_iff_lt (u v1 v2 a b : ℝ³) : LPv u v1 v2 (b - a) ↔ zl u v1 v2 a < zl u v1 v2 b := by
  unfold LPv zl LexPos3
  have e : ∀ p q : ℝ, (q - p = 0) ↔ (p = q) := fun p q => by constructor <;> intro h <;> linarith
  simp only [inner_sub_left, Prod.Lex.toLex_lt_toLex, Prod.Lex.lt_iff, ofLex_toLex, sub_pos, e]

theorem zl_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x) {i j : Fin 7}
    (hij : i ≠ j) : zl (uViewA x) (v1A x) (v2A x) (x i) ≠ zl (uViewA x) (v1A x) (v2A x) (x j) := by
  intro h
  apply not_Z_diff F hω hij
  unfold zl at h
  have h' := toLex_inj.mp h
  rw [Prod.mk.injEq] at h'
  have h'' := toLex_inj.mp h'.2
  rw [Prod.mk.injEq] at h''
  refine ⟨?_, ?_, ?_⟩ <;> simp only [inner_sub_left, sub_eq_zero]
  · exact h'.1
  · exact h''.1
  · exact h''.2

/-- A cycle in a linear order with no two non-adjacent local maxima is unimodal
(one peak, every other vertex has a strictly higher neighbour). -/
theorem uni_of_noTwoMax {α : Type*} [LinearOrder α] {n : ℕ} [NeZero n] (hn : (1 : ZMod n) ≠ 0)
    (f : ZMod n → α) (hinj : Function.Injective f)
    (h : ∀ i j : ZMod n, (f (i - 1) < f i ∧ f (i + 1) < f i) →
      (f (j - 1) < f j ∧ f (j + 1) < f j) → j = i ∨ j = i + 1 ∨ j = i - 1) :
    ∃ p : ZMod n, ∀ i : ZMod n, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have hm1 : ∀ i : ZMod n, i - 1 ≠ i := fun i h1 => hn (by
    have : i - 1 = i - 0 := by simpa using h1
    exact sub_right_injective this)
  have hp1 : ∀ i : ZMod n, i + 1 ≠ i := fun i h1 => hn (by simpa using h1)
  refine ⟨p, fun i hi => ?_⟩
  by_contra hc
  push Not at hc
  have hA : f (i - 1) < f i := lt_of_le_of_ne hc.1 (hinj.ne (hm1 i))
  have hB : f (i + 1) < f i := lt_of_le_of_ne hc.2 (hinj.ne (hp1 i))
  have hpm : f (p - 1) < f p := lt_of_le_of_ne (hp _ (Finset.mem_univ _)) (hinj.ne (hm1 p))
  have hpp : f (p + 1) < f p := lt_of_le_of_ne (hp _ (Finset.mem_univ _)) (hinj.ne (hp1 p))
  rcases h i p ⟨hA, hB⟩ ⟨hpm, hpp⟩ with h | h | h
  · exact hi h.symm
  · rw [← h] at hB; exact absurd hB (not_lt.mpr (hp i (Finset.mem_univ _)))
  · rw [← h] at hA; exact absurd hA (not_lt.mpr (hp i (Finset.mem_univ _)))

/-! ### 4. Named Props -/

/-- view-A predicate: `w` is lexicographically positive along `(uViewA, v1A, v2A)`. -/
abbrev LPA (x : Fin 7 → ℝ³) (w : ℝ³) : Prop := LPv (uViewA x) (v1A x) (v2A x) w

/-- level-0 height at view A. -/
noncomputable def zA (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, uViewA x⟫

/-- **NoAlt** (level 0): the 4-cycle `0,2,3,4` is not alternating, `z0 < z2` being known:
`¬ (z3 < z2 ∧ z3 < z4 ∧ z0 < z4)`. -/
def G13NoAlt (x : Fin 7 → ℝ³) : Prop := ¬ (zA x 3 < zA x 2 ∧ zA x 3 < zA x 4 ∧ zA x 0 < zA x 4)

/-- **NoAlt** in the lexicographic (full view A) order: not (`3 < 2`, `3 < 4`, `0 < 4`). -/
def G13NoAltLex (x : Fin 7 → ℝ³) : Prop :=
  ¬ (LPA x (x 2 - x 3) ∧ LPA x (x 4 - x 3) ∧ LPA x (x 4 - x 0))

/-- **Tie Prop** (isolated, open): when one of the level-0 equalities `z3 = z2`, `z3 = z4`, `z0 = z4` holds, the
lexicographic order (levels `v1A`, `v2A`) is not alternating. -/
def G13TieNoAlt (x : Fin 7 → ℝ³) : Prop :=
  (zA x 3 = zA x 2 ∨ zA x 3 = zA x 4 ∨ zA x 0 = zA x 4) → G13NoAltLex x

/-- **Uni5** (open Prop): the lex heights of the 5-cycle `0,2,5,3,4` are cyclically unimodal (one peak, every other
vertex has a lex-higher neighbour); this is the bridge's `huni` verbatim. -/
def G13Uni5 (x : Fin 7 → ℝ³) : Prop :=
  ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
    LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i - 1 : ZMod 5)) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) ∨
    LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i))

/-- Plain form of **Uni5**: no two non-adjacent local lex maxima on the 5-cycle `0,2,5,3,4`
(implies `G13Uni5`, see `uni5_of_noTwoMax`). -/
def G13NoTwoMax5 (x : Fin 7 → ℝ³) : Prop :=
  ∀ i j : ZMod 5,
    (LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i - 1 : ZMod 5))) ∧
     LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)))) →
    (LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) j) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (j - 1 : ZMod 5))) ∧
     LPA x (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) j) - x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (j + 1 : ZMod 5)))) →
    j = i ∨ j = i + 1 ∨ j = i - 1

theorem LPv_nonneg {u v1 v2 w : ℝ³} (h : LPv u v1 v2 w) : 0 ≤ ⟪w, u⟫ := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

theorem LPv_not_neg {u v1 v2 w : ℝ³} (h : LPv u v1 v2 w) (h' : LPv u v1 v2 (-w)) : False := by
  unfold LPv at h h'
  simp only [inner_neg_left] at h'
  rcases h with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩ <;> rcases h' with g0 | ⟨g0, g1 | ⟨g1, g2⟩⟩ <;> linarith

theorem noAltLex_of_noAlt {x : Fin 7 → ℝ³} (hA : G13NoAlt x) (hT : G13TieNoAlt x) :
    G13NoAltLex x := by
  by_cases hties : zA x 3 = zA x 2 ∨ zA x 3 = zA x 4 ∨ zA x 0 = zA x 4
  · exact hT hties
  · push Not at hties
    obtain ⟨n1, n2, n3⟩ := hties
    rintro ⟨h1, h2, h3⟩
    apply hA
    have l1 := LPv_nonneg h1
    have l2 := LPv_nonneg h2
    have l3 := LPv_nonneg h3
    simp only [inner_sub_left] at l1 l2 l3
    unfold zA at *
    refine ⟨lt_of_le_of_ne (by linarith) n1, lt_of_le_of_ne (by linarith) n2,
      lt_of_le_of_ne (by linarith) n3⟩

private theorem e34_eq (x : Fin 7 → ℝ³) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (s + t - 1) • (x 4 - x 0) + t • (x 5 - x 4) := by
  have h3 := sub_eq_iff_eq_add'.mp hx3
  rw [h3]; module

/-- `G13F3` plus the decomposition give the level-0 `NoAlt`. -/
theorem noAlt_of_F3 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hF3 : G13F3 x) : G13NoAlt x := by
  rintro ⟨_, h2, h3⟩
  have key : ⟪x 3 - x 4, uViewA x⟫ =
      (s + t - 1) * ⟪x 4 - x 0, uViewA x⟫ + t * ⟪x 5 - x 4, uViewA x⟫ := by
    rw [e34_eq x hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold G13F3 at hF3
  unfold zA at *
  simp only [inner_sub_left] at key hF3
  nlinarith [mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < ⟪x 4, uViewA x⟫ - ⟪x 0, uViewA x⟫),
    mul_pos ht (by linarith : 0 < ⟪x 5, uViewA x⟫ - ⟪x 4, uViewA x⟫)]

/-- `G13F3` plus the decomposition give the lex `NoAlt` (no tie Prop needed). -/
theorem noAltLex_of_F3 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hF3 : G13F3 x) : G13NoAltLex x := by
  rintro ⟨_, h2, h3⟩
  have h45 : LPA x (x 5 - x 4) := by
    refine Or.inl ?_
    have : ⟪x 5 - x 4, uViewA x⟫ = -⟪x 4 - x 5, uViewA x⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    have h := hF3; unfold G13F3 at h; rw [this]; linarith
  have h34 : LPA x (x 3 - x 4) := by
    rw [e34_eq x hx3]
    exact LPv_add (LPv_smul (by linarith) h3) (LPv_smul ht h45)
  exact LPv_not_neg h34 (by rwa [show -(x 3 - x 4) = x 4 - x 3 by abel])

/-! ### 5. Unimodality -/

theorem noTwoMax4 {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (h01 : f 0 < f 1)
    (hna : ¬ (f 2 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 3)) :
    ∀ i j : ZMod 4, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
      j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl <;> rcases t j with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, f0, f1, f2, f3] at hi hj ⊢ <;>
    first
    | decide
    | exact absurd (lt_trans h01 hi.2) (lt_irrefl _)
    | exact absurd (lt_trans h01 hj.2) (lt_irrefl _)
    | exact (hna ⟨hi.2, hj.1, hj.2⟩).elim
    | exact (hna ⟨hj.2, hi.1, hi.2⟩).elim

/-- **Target 1.** The lex heights of `![0,2,3,4]` at view A are cyclically unimodal from `z0 < z2` and the lex
`NoAlt`. -/
theorem g13_unimodal_noAlt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x)
    (h02 : LPA x (x 2 - x 0)) (hNA : G13NoAltLex x) :
    ∃ p : ZMod 4, ∀ i : ZMod 4, i ≠ p →
      LPv (uViewA x) (v1A x) (v2A x)
        (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i - 1 : ZMod 4)) - x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) ∨
      LPv (uViewA x) (v1A x) (v2A x)
        (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) (i + 1 : ZMod 4)) - x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) := by
  set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zl (uViewA x) (v1A x) (v2A x) (x ((![0, 2, 3, 4] : ZMod 4 → Fin 7) i)) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zl_ne F hω (fun h => hne (r0234_inj' h)) hij
  have h01 : f 0 < f 1 := (LPv_iff_lt _ _ _ (x 0) (x 2)).mp h02
  have hna : ¬ (f 2 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 3) := by
    rintro ⟨a, b, c⟩
    exact hNA ⟨(LPv_iff_lt _ _ _ (x 3) (x 2)).mpr a, (LPv_iff_lt _ _ _ (x 3) (x 4)).mpr b,
      (LPv_iff_lt _ _ _ (x 0) (x 4)).mpr c⟩
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (noTwoMax4 f h01 hna)
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h | h
  · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
  · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

theorem uni5_of_noTwoMax {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x)
    (h : G13NoTwoMax5 x) : G13Uni5 x := by
  set f : ZMod 5 → Lex (ℝ × Lex (ℝ × ℝ)) :=
    fun i => zl (uViewA x) (v1A x) (v2A x) (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i)) with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact zl_ne F hω (fun h => hne (r02534_inj h)) hij
  obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj (fun i j hi hj =>
    h i j ⟨(LPv_iff_lt _ _ _ _ _).mpr hi.1, (LPv_iff_lt _ _ _ _ _).mpr hi.2⟩
      ⟨(LPv_iff_lt _ _ _ _ _).mpr hj.1, (LPv_iff_lt _ _ _ _ _).mpr hj.2⟩)
  refine ⟨p, fun i hi => ?_⟩
  rcases hp i hi with h | h
  · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
  · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 6. Assemblies -/

private theorem hu0_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : 0 < omega4 x) : uViewA x ≠ 0 := by
  have hN2 : 0 < ⟪F.N 2, uViewA x⟫ := N2_u0_pos F (by linarith)
  intro h; rw [h, inner_zero_right] at hN2; exact lt_irrefl _ hN2

private theorem face0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (-⟪F.N 0, uViewA x⟫) (-⟪F.N 0, v1A x⟫) (-⟪F.N 0, v2A x⟫) := by
  have hN0v1 : ⟪F.N 0, v1A x⟫ = 0 := by
    rw [v1A_inner, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring
  have := (N0_v2 F).2
  exact Or.inr ⟨by rw [N0_u0 F]; simp, Or.inr ⟨by rw [hN0v1]; simp, by rw [(N0_v2 F).1]; linarith⟩⟩

private theorem face4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    LexPos3 (-⟪F.N 4, uViewA x⟫) (-⟪F.N 4, v1A x⟫) (-⟪F.N 4, v2A x⟫) := by
  have hN4v1 := (N4_v1 F).2
  exact Or.inr ⟨by rw [N4_u0 F]; simp, Or.inl (by linarith)⟩

/-- **Target 2 (core).** View A on rim `0-2-3-4` with the lex `NoAlt`; `N6` lex-positive (`N6 . uA > 0`, or `= 0`
with the lower levels positive). -/
theorem g13_viewA_rupert_noAltLex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc : 1 < Yf x 4 2) (hF2 : G13F2 x) (hNA : G13NoAltLex x)
    (hF4 : LexPos3 ⟪F.N 6, uViewA x⟫ ⟪F.N 6, v1A x⟫ ⟪F.N 6, v2A x⟫) :
    IsRupert (univ.image x) := by
  have hω : 0 < omega4 x := hC.2.1
  obtain ⟨hN7, hN8, hN3⟩ := facings_A F hc
  have hN2 : 0 < ⟪F.N 2, uViewA x⟫ := N2_u0_pos F (by linarith)
  refine rimAny F (uViewA x) (v1A x) (v2A x) (hu0_ne F hω) (by decide : 3 ≤ 4) ![0, 2, 3, 4]
    r0234_inj' ![0, 7, 8, 4] ![2, 6, 3, 3] r0234_a_mem' r0234_b_mem' (orientSign x)
    (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact edge02_02 F
    · exact rim0234_edge1_orient F
    · exact (rim0234Orient34 F).1
    · exact (rim0234Orient34 F).2
  · intro i
    fin_cases i
    · exact face0 F
    · change LexPos3 (-⟪F.N 7, uViewA x⟫) (-⟪F.N 7, v1A x⟫) (-⟪F.N 7, v2A x⟫)
      exact Or.inl (by linarith)
    · change LexPos3 (-⟪F.N 8, uViewA x⟫) (-⟪F.N 8, v1A x⟫) (-⟪F.N 8, v2A x⟫)
      exact Or.inl (by linarith)
    · exact face4 F
  · intro i
    fin_cases i
    · exact Or.inl hN2
    · exact hF4
    · exact Or.inl hN3
    · exact Or.inl hN3
  · have h02 : LPA x (x 2 - x 0) := by
      refine Or.inl ?_
      have : ⟪x 2 - x 0, uViewA x⟫ = -⟪x 0 - x 2, uViewA x⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      have h := hF2; unfold G13F2 at h; rw [this]; linarith
    exact g13_unimodal_noAlt F hω h02 hNA

/-- **Target 2.** `g13_viewA_rupert` with `G13F3` replaced by level-0 `NoAlt` and the isolated tie Prop; the
decomposition, `0 < t`, `1 < s + t` are no longer needed. -/
theorem g13_viewA_rupert_noAlt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc : 1 < Yf x 4 2) (hF2 : G13F2 x) (hNA : G13NoAlt x) (hT : G13TieNoAlt x)
    (hF4 : G13F4 x F) : IsRupert (univ.image x) :=
  g13_viewA_rupert_noAltLex F hC hc hF2 (noAltLex_of_noAlt hNA hT) (Or.inl hF4)

/-- The old theorem as a special case: `G13F3` and the decomposition give `NoAlt` (lex, no tie Prop). -/
theorem g13_viewA_rupert_of_F3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc : 1 < Yf x 4 2) (hF2 : G13F2 x) (hF3 : G13F3 x) (hF4 : G13F4 x F) :
    IsRupert (univ.image x) :=
  g13_viewA_rupert_noAltLex F hC hc hF2 (noAltLex_of_F3 ht hst hx3 hF3) (Or.inl hF4)

/-- **Target 3.** View A on the 5-rim `0-2-5-3-4` when `N6` is lex-negative (`N6 . uA < 0`, or `= 0` with lower
levels negative); unimodality is the named Prop `G13Uni5`.  Orientation handled by `rimAny` (reverse rim). -/
theorem g13_viewA_rupert_5rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc : 1 < Yf x 4 2)
    (hN6 : LexPos3 (-⟪F.N 6, uViewA x⟫) (-⟪F.N 6, v1A x⟫) (-⟪F.N 6, v2A x⟫))
    (hU : G13Uni5 x) : IsRupert (univ.image x) := by
  have hω : 0 < omega4 x := hC.2.1
  obtain ⟨hN7, hN8, hN3⟩ := facings_A F hc
  have hN2 : 0 < ⟪F.N 2, uViewA x⟫ := N2_u0_pos F (by linarith)
  refine rimAny F (uViewA x) (v1A x) (v2A x) (hu0_ne F hω) (by decide : 3 ≤ 5)
    ![0, 2, 5, 3, 4] r02534_inj ![0, 6, 6, 8, 4] ![2, 2, 3, 3, 3] r02534_a_mem r02534_b_mem
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ hU
  · intro i
    fin_cases i
    · exact edge02_02 F
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      rw [det3_perm23]; linarith [edge25_26 F]
    · show orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      rw [show x 3 - x 5 = -(x 5 - x 3) by abel, det3_neg_left, det3_perm23]
      linarith [edge35_36 F]
    · show orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0
      rw [det3_perm23]; linarith [edge34_38 F]
    · show orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, det3_neg_left, det3_perm23]
      linarith [edge04_34 F]
  · intro i
    fin_cases i
    · exact face0 F
    · exact hN6
    · exact hN6
    · change LexPos3 (-⟪F.N 8, uViewA x⟫) (-⟪F.N 8, v1A x⟫) (-⟪F.N 8, v2A x⟫)
      exact Or.inl (by linarith)
    · exact face4 F
  · intro i
    fin_cases i
    · exact Or.inl hN2
    · exact Or.inl hN2
    · exact Or.inl hN3
    · exact Or.inl hN3
    · exact Or.inl hN3

/-- **Target 4.** Dispatch on the lex sign of `N6` (`N6 = 0` along all three levels is impossible,
`N6_not_Z`): positive gives the 4-rim with `NoAlt` (+ tie Prop), negative the 5-rim with `G13Uni5`. -/
theorem g13_viewA_rupert_all {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc : 1 < Yf x 4 2) (hF2 : G13F2 x)
    (hA : LPA x (F.N 6) → G13NoAltLex x) (hB : LPA x (-F.N 6) → G13Uni5 x) :
    IsRupert (univ.image x) := by
  rcases LPv_trich (uViewA x) (v1A x) (v2A x) (F.N 6) with h | h | h
  · exact g13_viewA_rupert_noAltLex F hC hc hF2 (hA h) h
  · refine g13_viewA_rupert_5rim F hC hc ?_ (hB h)
    have h' := h
    unfold LPv at h'
    simpa only [inner_neg_left] using h'
  · exact absurd h (N6_not_Z F hC.2.1)

/-- Level-0 form of `g13_viewA_rupert_all`: `NoAlt` and the tie Prop when `N6` is lex-positive, the plain
"no two non-adjacent local maxima" condition when it is lex-negative. -/
theorem g13_viewA_rupert_all' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc : 1 < Yf x 4 2) (hF2 : G13F2 x)
    (hA : LPA x (F.N 6) → G13NoAlt x) (hT : G13TieNoAlt x)
    (hB : LPA x (-F.N 6) → G13NoTwoMax5 x) : IsRupert (univ.image x) :=
  g13_viewA_rupert_all F hC hc hF2 (fun h => noAltLex_of_noAlt (hA h) hT)
    (fun h => uni5_of_noTwoMax F hC.2.1 (hB h))

end Minimality.G13ViewA2
