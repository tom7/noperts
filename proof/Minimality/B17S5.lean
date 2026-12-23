module

public import Minimality.B17W
public import Minimality.B17E5

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-- lex-strict "vertex `v` below vertex `w`" at the view triple `(b, d, e)`. -/
def LL (x : Fin 7 → ℝ³) (b d e : ℝ³) (v w : Fin 7) : Prop :=
  LexLt3 (⟪x v, b⟫, ⟪x v, d⟫, ⟪x v, e⟫) (⟪x w, b⟫, ⟪x w, d⟫, ⟪x w, e⟫)

theorem ll_of_lt {b d e : ℝ³} {v w : Fin 7} (h : ⟪x v, b⟫ < ⟪x w, b⟫) : LL x b d e v w :=
  Or.inl (by simpa using h)

theorem ll_of_eq_lt {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ < ⟪x w, d⟫) :
    LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inl (by simpa using h1)⟩

theorem ll_of_le_tie {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ ≤ ⟪x w, b⟫) (h1 : ⟪x v, d⟫ < ⟪x w, d⟫) :
    LL x b d e v w := by
  rcases h0.lt_or_eq with h | h
  · exact ll_of_lt h
  · exact ll_of_eq_lt h h1

theorem lp_pos {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem lp_tie {a b c : ℝ} (h : a = 0) (h1 : 0 < b) : LexPos3 a b c := Or.inr ⟨h, Or.inl h1⟩
theorem lp_tie2 {a b c : ℝ} (h : a = 0) (h1 : b = 0) (h2 : 0 < c) : LexPos3 a b c :=
  Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩
theorem lp_neg {a b c : ℝ} (h : a < 0) : LexPos3 (-a) b c := Or.inl (neg_pos.2 h)

/-- The generic closer: a rim cycle with strict lex pairs. -/
theorem gen_closer (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (hk : 4 ≤ k)
    (hinj : Function.Injective c) (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn) (b d e : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫)) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LL x b d e (c (p.1 : ℕ)) (c (p.2 : ℕ))) (hok : pairsRU k prs = true) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, b, d, e, hk, hinj, hcyc, hU, hD,
    robUniLex_of_pairs _ prs (fun p hp => h p hp) hok⟩

abbrev FU (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫
abbrev FD (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫)

def ppLong : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
def ppShort : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def mmShort : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def mmLong : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem ppLong_inj : Function.Injective ppLong := by decide
theorem ppShort_inj : Function.Injective ppShort := by decide
theorem mmShort_inj : Function.Injective mmShort := by decide
theorem mmLong_inj : Function.Injective mmLong := by decide
theorem ppLong_cyc : S0xCycUD s0x_S24 ppLong {2, 3, 6, 7} {0, 1, 4, 5, 8} := by decide +kernel
theorem ppShort_cyc : S0xCycUD s0x_S24 ppShort {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel
theorem mmShort_cyc : S0xCycUD s0x_S24 mmShort {6, 7} {2, 3, 5, 8} := by decide +kernel
theorem mmLong_cyc : S0xCycUD s0x_S24 mmLong {6, 7, 8} {2, 3, 4, 5} := by decide +kernel

/-- facet hypotheses of `ppLong`: up `2,3,6,7`, down `0,1,4,5,8`. -/
theorem ppLong_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g4 : FD F b d e 4) (g5 : FD F b d e 5) (g8 : FD F b d e 8)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (ppLong (p.1 : ℕ)) (ppLong (p.2 : ℕ)))
    (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F ppLong (by norm_num) ppLong_inj _ _ ppLong_cyc b d e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem ppShort_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (ppShort (p.1 : ℕ)) (ppShort (p.2 : ℕ)))
    (hok : pairsRU 4 prs = true) : Gen.LexAny F := by
  refine gen_closer F ppShort (by norm_num) ppShort_inj _ _ ppShort_cyc b d e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

theorem mmShort_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g5 : FD F b d e 5) (g8 : FD F b d e 8)
    (h25 : LL x b d e 2 5) (h63 : LL x b d e 6 3) : Gen.LexAny F := by
  refine gen_closer F mmShort (by norm_num) mmShort_inj _ _ mmShort_cyc b d e ?_ ?_ [(0, 1), (3, 2)] ?_
    (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h25
    · exact h63

private theorem mmLong_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h25 : LL x b d e 2 5) (h64 : LL x b d e 6 4) (h3 : LL x b d e 4 3 ∨ LL x b d e 5 3) :
    Gen.LexAny F := by
  rcases h3 with h3 | h3
  · refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e ?_ ?_ [(0, 1), (4, 3), (3, 2)] ?_
      (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h25
      · exact h64
      · exact h3
  · refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e ?_ ?_ [(0, 1), (4, 3), (1, 2)] ?_
      (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h25
      · exact h64
      · exact h3

/-! instance checks of the pair certificates -/
example : pairsRU 5 [(1, 0), (0, 4), (2, 3)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (2, 3)] = true := by decide
example : pairsRU 4 [(1, 0), (0, 3), (2, 3)] = true := by decide
example : pairsRU 4 [(0, 1), (1, 2)] = true := by decide
example : pairsRU 5 [(1, 0), (0, 4), (1, 2), (2, 3)] = true := by decide


/-! ## the sign-facts closer for `W` and `W0` -/

theorem fu_of {a b c : ℝ} (h : 0 ≤ a) (h1 : a = 0 → 0 < b) : LexPos3 a b c := by
  rcases h.lt_or_eq with h | h
  · exact lp_pos h
  · exact lp_tie h.symm (h1 h.symm)

theorem fd_of {a b c : ℝ} (h : a ≤ 0) (h1 : a = 0 → b < 0) : LexPos3 (-a) (-b) (-c) := by
  rcases h.lt_or_eq with h | h
  · exact lp_neg h
  · exact lp_tie (by rw [h]; simp) (neg_pos.2 (h1 h))

/-- facet `8` class from its three values: up (with `0 ≤ n8b`) or down. -/
theorem class8 {a b c : ℝ} (hc : 0 < c) : (LexPos3 a b c ∧ 0 ≤ a) ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (lp_neg h)
  · rcases lt_trichotomy b 0 with h1 | h1 | h1
    · exact Or.inr (lp_tie (by rw [h]; simp) (neg_pos.2 h1))
    · exact Or.inl ⟨lp_tie2 h h1 hc, h.ge⟩
    · exact Or.inl ⟨lp_tie h h1, h.ge⟩
  · exact Or.inl ⟨lp_pos h, h.le⟩

theorem pp_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h8 : (FU F b d e 8 ∧ 0 ≤ ⟪F.N 8, b⟫) ∨ FD F b d e 8)
    (h64 : 0 ≤ ⟪F.N 8, b⟫ → ⟪x 6, b⟫ < ⟪x 4, b⟫)
    (hA : (LL x b d e 2 0 ∧ LL x b d e 0 4 ∧ LL x b d e 6 3) ∨ (LL x b d e 0 2 ∧ LL x b d e 2 6 ∧ LL x b d e 6 3)) :
    Gen.LexAny F := by
  rcases h8 with ⟨hu, hn⟩ | hd
  · rcases hA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · refine ppShort_closer F b d e f2 f3 f6 f7 hu g0 g1 g4 g5 [(1, 0), (0, 3), (2, 3)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact ll_of_lt (h64 hn)
    · refine ppShort_closer F b d e f2 f3 f6 f7 hu g0 g1 g4 g5 [(0, 1), (1, 2)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact a1
      · exact a2
  · rcases hA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · refine ppLong_closer F b d e f2 f3 f6 f7 g0 g1 g4 g5 hd [(1, 0), (0, 4), (2, 3)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact a3
    · refine ppLong_closer F b d e f2 f3 f6 f7 g0 g1 g4 g5 hd [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact a3

theorem mm_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h8 : (FU F b d e 8 ∧ 0 ≤ ⟪F.N 8, b⟫) ∨ FD F b d e 8)
    (h25 : ⟪x 2, b⟫ < ⟪x 5, b⟫) (h63 : ⟪x 6, b⟫ < ⟪x 3, b⟫) (h64 : 0 ≤ ⟪F.N 8, b⟫ → ⟪x 6, b⟫ < ⟪x 4, b⟫)
    (h3 : ⟪x 4, b⟫ < ⟪x 3, b⟫ ∨ ⟪x 5, b⟫ < ⟪x 3, b⟫) : Gen.LexAny F := by
  rcases h8 with ⟨hu, hn⟩ | hd
  · exact mmLong_closer F b d e f6 f7 hu g2 g3 g4 g5 (ll_of_lt h25) (ll_of_lt (h64 hn))
      (h3.imp ll_of_lt ll_of_lt)
  · exact mmShort_closer F b d e f6 f7 g2 g3 g5 hd (ll_of_lt h25) (ll_of_lt h63)

/-- **W-closer (sign facts).**  View `(b, d, e)` with the facet facts of `W` / `W0`; `dp` / `dm` the two tilts. -/
theorem w_closer (F : S0xFac 9 s0x_S24 x) (b dp dm e : ℝ³)
    (n0 : ⟪F.N 0, b⟫ < 0) (n1 : ⟪F.N 1, b⟫ < 0) (n4 : ⟪F.N 4, b⟫ < 0) (n6 : 0 < ⟪F.N 6, b⟫)
    (n7 : 0 < ⟪F.N 7, b⟫) (n2 : ⟪F.N 2, b⟫ = 0) (n5 : ⟪F.N 5, b⟫ ≤ 0)
    (n8e : 0 < ⟪F.N 8, e⟫)
    (hcase :
      (0 ≤ ⟪F.N 3, b⟫ ∧ (⟪F.N 3, b⟫ = 0 → 0 < ⟪F.N 3, dp⟫) ∧ 0 < ⟪F.N 2, dp⟫ ∧
        (⟪F.N 5, b⟫ = 0 → ⟪F.N 5, dp⟫ < 0) ∧
        ((LL x b dp e 2 0 ∧ LL x b dp e 0 4 ∧ LL x b dp e 6 3) ∨
          (LL x b dp e 0 2 ∧ LL x b dp e 2 6 ∧ LL x b dp e 6 3)) ∧
        (0 ≤ ⟪F.N 8, b⟫ → ⟪x 6, b⟫ < ⟪x 4, b⟫)) ∨
      (⟪F.N 3, b⟫ ≤ 0 ∧ (⟪F.N 3, b⟫ = 0 → ⟪F.N 3, dm⟫ < 0) ∧ ⟪F.N 2, dm⟫ < 0 ∧
        (⟪F.N 5, b⟫ = 0 → ⟪F.N 5, dm⟫ < 0) ∧ ⟪x 2, b⟫ < ⟪x 5, b⟫ ∧ ⟪x 6, b⟫ < ⟪x 3, b⟫ ∧
        (0 ≤ ⟪F.N 8, b⟫ → ⟪x 6, b⟫ < ⟪x 4, b⟫) ∧ (⟪x 4, b⟫ < ⟪x 3, b⟫ ∨ ⟪x 5, b⟫ < ⟪x 3, b⟫))) :
    Gen.LexAny F := by
  rcases hcase with ⟨h3, h3t, h2, h5, hA, h64⟩ | ⟨h3, h3t, h2, h5, h25, h63, h64, h34⟩
  · -- tilt `dp`
    refine pp_closer F b dp e ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h64 hA
    · exact lp_tie n2 h2
    · exact fu_of h3 h3t
    · exact lp_pos n6
    · exact lp_pos n7
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n4
    · exact fd_of n5 h5
    · exact class8 n8e
  · refine mm_closer F b dm e ?_ ?_ ?_ ?_ ?_ ?_ ?_ h25 h63 h64 h34
    · exact lp_pos n6
    · exact lp_pos n7
    · exact fd_of n2.le (fun _ => h2)
    · exact fd_of h3 h3t
    · exact lp_neg n4
    · exact fd_of n5 h5
    · exact class8 n8e


/-! ## Wfour: the closer at `Wn` from the depth identities -/

theorem n2_V025_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, -V025 x⟫ = 0 := by
  rw [inner_neg_right, inner_N_V025 F 2, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  have e5 := b17_frep F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [← y0, ← y1, ← y2] at e5
  have ho := yf52_mul_o5 F
  have hk : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  have h6 : F.f 2 (x 6) = (o5_of x + 1) * F.f 2 (x 1) := by
    apply mul_left_cancel₀ hk
    linear_combination (-1 : ℝ) * e5 + (-F.f 2 (x 1)) * ho
  rw [h6]; ring

theorem inner_Wn (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * ⟪F.N t, -V025 x⟫ := by
  rw [Wn, real_inner_smul_right]

theorem tilt_val (x : Fin 7 → ℝ³) (u : ℝ) :
    ⟪x 0 - x 2, (x 0 - x 1) + u • (x 2 - x 0)⟫ = B025 x - u * (A025 x + B025 x) := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have h1 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have h2 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [h1, h2]
  set e0 := x 0 - x 1
  set e2 := x 2 - x 1
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_right, c02]
  unfold A025 B025
  rw [g00, g01, g11]
  ring

theorem tilt_n2 (F : S0xFac 9 s0x_S24 x) (u : ℝ) : 0 < ⟪F.N 2, (x 0 - x 1) + u • (x 2 - x 0)⟫ := by
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 2 0 (by decide),
    F.zero 2 2 (by decide)]
  have := F.neg 2 1 (by decide)
  linarith

theorem min_lt_comb {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (ha : 0 < a) (hb : 0 < b) :
    a < s * a + t * b ∨ b < s * a + t * b := by
  rcases le_total a b with h | h
  · left
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 h), mul_pos (sub_pos.2 hst) ha]
  · right
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 h), mul_pos (sub_pos.2 hst) hb]

theorem wfour_closer (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hS3 : 0 < ⟪F.N 7, -V025 x⟫ ∧ ⟪F.N 4, -V025 x⟫ < 0 ∧ ⟪F.N 1, -V025 x⟫ < 0 ∧
      0 < ⟪F.N 6, -V025 x⟫ ∧ ⟪F.N 0, -V025 x⟫ < 0 ∧ ⟪F.N 5, -V025 x⟫ < 0)
    (hR : 0 < R17 x) (hup : (rho17 x - N17 x) * P17 x < R17 x)
    (h36 : ⟪x 6, Wn x⟫ < ⟪x 3, Wn x⟫) (h86 : 0 ≤ ⟪F.N 8, Wn x⟫ → ⟪x 6, Wn x⟫ < ⟪x 4, Wn x⟫) :
    Gen.LexAny F := by
  obtain ⟨n7, n4, n1, n6, n0, n5⟩ := hS3
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hB' : 0 < B025 x := by unfold B025; exact hB
  have hk : 0 < Yf x 5 2 := yf52_pos' F
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos hk hAB)
  have sc : ∀ {t : Fin 9}, ⟪F.N t, -V025 x⟫ < 0 → ⟪F.N t, Wn x⟫ < 0 := fun {t} h => by
    rw [inner_Wn F t]; exact mul_neg_of_pos_of_neg hc0 h
  have sp : ∀ {t : Fin 9}, 0 < ⟪F.N t, -V025 x⟫ → 0 < ⟪F.N t, Wn x⟫ := fun {t} h => by
    rw [inner_Wn F t]; exact mul_pos hc0 h
  have n2 : ⟪F.N 2, Wn x⟫ = 0 := by rw [inner_Wn F 2, n2_V025_zero F, mul_zero]
  obtain ⟨d0, d2, d6, d3, d4, d5⟩ := depth_all F hO
  have hAZ : 0 < Z17 x := div_pos hM hA
  have hT : 0 < T17 x := div_pos hB hA
  have hc4 : 0 < Yf x 4 2 := yf42_pos' F
  have hf5 : 0 < Yf x 5 2 := hk
  -- depth differences at `Wn`
  have z02 : ⟪x 0, Wn x⟫ = ⟪x 2, Wn x⟫ := by
    have : ⟪x 0 - x 1, Wn x⟫ = ⟪x 2 - x 1, Wn x⟫ := by rw [d0, d2]
    rw [inner_sub_left, inner_sub_left] at this; linarith
  have z60 : ⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫ = S17 x - P17 x := by
    have h1 : ⟪x 6 - x 1, Wn x⟫ = S17 x := d6
    have h2 : ⟪x 0 - x 1, Wn x⟫ = P17 x := d0
    rw [inner_sub_left] at h1 h2; linarith
  have z40 : ⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫ = Yf x 4 2 * (R17 x + (N17 x - rho17 x) * P17 x) := by
    rw [← inner_sub_left]; exact d4
  have z50 : ⟪x 5, Wn x⟫ - ⟪x 0, Wn x⟫ = Yf x 5 2 * (R17 x + (o5_of x - rho17 x) * P17 x) := by
    rw [← inner_sub_left]; exact d5
  have z4p : 0 < ⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫ := by
    rw [z40]; exact mul_pos hc4 (by linarith only [hup])
  have hPm : 0 ≤ (o5_of x - rho17 x) * P17 x := by
    have : (o5_of x - rho17 x) * P17 x = (o5_of x - rho17 x) ^ 2 * Z17 x / (1 + T17 x) := by
      simp only [P17]; ring
    rw [this]; exact div_nonneg (mul_nonneg (sq_nonneg _) hAZ.le) (by linarith)
  have z5p : 0 < ⟪x 5, Wn x⟫ - ⟪x 0, Wn x⟫ := by
    rw [z50]; exact mul_pos hf5 (by linarith)
  have z3e : ⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫ =
      s * (⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫) + t * (⟪x 5, Wn x⟫ - ⟪x 0, Wn x⟫) := by
    have := congrArg (fun y => ⟪y, Wn x⟫) hx3
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at this
    linarith
  have h34 : ⟪x 4, Wn x⟫ < ⟪x 3, Wn x⟫ ∨ ⟪x 5, Wn x⟫ < ⟪x 3, Wn x⟫ := by
    have := min_lt_comb hs ht hst z4p z5p
    rcases this with h | h
    · left; linarith
    · right; linarith
  -- tilts
  have hQ := (div_pos hB hAB)
  have hn8e : 0 < ⟪F.N 8, x 6 - x 1⟫ := v36_t8 F
  have common : ∀ dp dm : ℝ³, _ → Gen.LexAny F := fun dp dm hc =>
    w_closer F (Wn x) dp dm (x 6 - x 1) (sc n0) (sc n1) (sc n4) (sp n6) (sp n7) n2 (sc n5).le hn8e hc
  have z04 : ⟪x 0, Wn x⟫ < ⟪x 4, Wn x⟫ := by linarith
  have z05 : ⟪x 0, Wn x⟫ < ⟪x 5, Wn x⟫ := by linarith
  rcases lt_or_ge 0 ⟪F.N 3, Wn x⟫ with h3 | h3
  · rcases le_or_gt (S17 x) (P17 x) with hSP | hSP
    · have tv := tilt_val x (B025 x / (2 * (A025 x + B025 x)))
      have e1 : B025 x / (2 * (A025 x + B025 x)) * (A025 x + B025 x) = B025 x / 2 := by
        field_simp
      rw [e1, inner_sub_left] at tv
      refine common ((x 0 - x 1) + (B025 x / (2 * (A025 x + B025 x))) • (x 2 - x 0)) (-(x 0 - x 1))
        (Or.inl ⟨h3.le, fun h => absurd h h3.ne', tilt_n2 F _, fun h => absurd h (sc n5).ne,
          Or.inl ⟨ll_of_eq_lt z02.symm (by linarith), ll_of_lt z04, ll_of_lt h36⟩, h86⟩)
    · have tv := tilt_val x (2 * B025 x / (A025 x + B025 x))
      have e1 : 2 * B025 x / (A025 x + B025 x) * (A025 x + B025 x) = 2 * B025 x := by
        field_simp
      rw [e1, inner_sub_left] at tv
      refine common ((x 0 - x 1) + (2 * B025 x / (A025 x + B025 x)) • (x 2 - x 0)) (-(x 0 - x 1))
        (Or.inl ⟨h3.le, fun h => absurd h h3.ne', tilt_n2 F _, fun h => absurd h (sc n5).ne,
          Or.inr ⟨ll_of_eq_lt z02 (by linarith only [hB', tv, z02, z60, hSP]), ll_of_lt (by linarith only [hB', tv, z02, z60, hSP]), ll_of_lt h36⟩, h86⟩)
  · have m3 : ⟪F.N 3, -(x 0 - x 1)⟫ < 0 := by
      rw [inner_neg_right, F.inner_sub, F.zero 3 0 (by decide)]
      have := F.neg 3 1 (by decide)
      linarith
    have m2 : ⟪F.N 2, -(x 0 - x 1)⟫ < 0 := by
      rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      have := F.neg 2 1 (by decide)
      linarith
    exact common 0 (-(x 0 - x 1))
      (Or.inr ⟨h3, fun _ => m3, m2, fun h => absurd h (sc n5).ne, by linarith, h36, h86, h34⟩)


/-! ## `R > 0` (A17 (81)): `R = |F0|^2`, `F0 = E2 + rho P0 / (1+T) - delta E / (1+T)` -/

theorem R17_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < R17 x := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hA' : A025 x ≠ 0 := by unfold A025; exact hA.ne'
  have hB' : 0 < B025 x := by unfold B025; exact hB
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hZ' : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := hM.ne'
  have hAB : A025 x + B025 x ≠ 0 := by linarith
  obtain ⟨t, h0, h1, h2, h6⟩ : ∃ t : Fin 9, 0 ∈ s0x_S24 t ∧ 1 ∈ s0x_S24 t ∧ 2 ∈ s0x_S24 t ∧ 6 ∉ s0x_S24 t := by
    decide
  set F0 : ℝ³ := (x 6 - x 1) + (rho17 x / (1 + T17 x)) • ((x 0 - x 1) + T17 x • (x 2 - x 1)) -
    (del17 x / (1 + T17 x)) • ((x 2 - x 1) - (x 0 - x 1)) with hF0
  have hne : F0 ≠ 0 := by
    intro h
    have e := congrArg (fun y => ⟪F.N t, y⟫) h
    simp only [hF0, inner_add_right, inner_sub_right, real_inner_smul_right, F.inner_sub, F.zero t 0 h0,
      F.zero t 1 h1, F.zero t 2 h2, inner_zero_right] at e
    have := F.neg t 6 h6
    linarith
  have hpos : 0 < ⟪F0, F0⟫ := real_inner_self_pos.2 hne
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
  have key : ⟪F0, F0⟫ = R17 x := by
    set e0 := x 0 - x 1
    set e2 := x 2 - x 1
    set e6 := x 6 - x 1
    have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
    have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
    have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
    simp only [hF0, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, c02, c06, c26]
    rw [← g00, ← g01, ← g02, ← g11, ← g12, ← g22]
    have h1T : 1 + T17 x ≠ 0 := ne_of_gt (by have : 0 < T17 x := div_pos hB' hA0; linarith)
    have hZ : Z17 x ≠ 0 := by unfold Z17; exact div_ne_zero hZ' hA'
    simp only [R17, rho17, del17]
    unfold T17 Z17 delta012 at *
    unfold A025 B025 at *
    field_simp
    ring
  rw [← key]; exact hpos

end Minimality.B17
