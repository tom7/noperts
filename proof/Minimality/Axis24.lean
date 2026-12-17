module

public import Minimality.Wire60
public import Minimality.B17S5W

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.ChainAssembly Minimality.T24.Corner Minimality.B17 Minimality.CoverOB1 Minimality.T24.Sym Minimality.Wire60

namespace Minimality.Axis24

variable {x : Fin 7 → ℝ³}

/-! ## lexicographic helpers -/

def LexNN (a b c : ℝ) : Prop := LexPos3 a b c ∨ (a = 0 ∧ b = 0 ∧ c = 0)

theorem lp_congr {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (e1 : a = a') (e2 : b = b') (e3 : c = c') :
    LexPos3 a' b' c' := by
  subst e1 e2 e3; exact h

theorem lp_smul {s a b c : ℝ} (hs : 0 < s) (h : LexPos3 a b c) : LexPos3 (s * a) (s * b) (s * c) := by
  rcases h with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact Or.inl (mul_pos hs h)
  · exact Or.inr ⟨by rw [h1]; ring, Or.inl (mul_pos hs h2)⟩
  · exact Or.inr ⟨by rw [h1]; ring, Or.inr ⟨by rw [h2]; ring, mul_pos hs h3⟩⟩

theorem nn_smul {s a b c : ℝ} (hs : 0 < s) (h : LexNN a b c) : LexNN (s * a) (s * b) (s * c) := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl (lp_smul hs h)
  · exact Or.inr ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring⟩

theorem lp_add_nn {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (h' : LexNN a' b' c') :
    LexPos3 (a + a') (b + b') (c + c') := by
  unfold LexPos3 at h ⊢
  rcases h' with h' | ⟨h1', h2', h3'⟩
  · unfold LexPos3 at h'
    rcases h with h | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases h' with h' | ⟨h1', h2' | ⟨h2', h3'⟩⟩ <;>
    first
    | (left; linarith)
    | (right; refine ⟨by linarith, ?_⟩
       first
       | (left; linarith)
       | (right; exact ⟨by linarith, by linarith⟩))
  · rcases h with h | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    first
    | (left; linarith)
    | (right; refine ⟨by linarith, ?_⟩
       first
       | (left; linarith)
       | (right; exact ⟨by linarith, by linarith⟩))

theorem lex_trich (d e f : ℝ) : LexNN d e f ∨ LexNN (-d) (-e) (-f) := by
  rcases lt_trichotomy d 0 with h | h | h
  · exact Or.inr (Or.inl (Or.inl (neg_pos.2 h)))
  · rcases lt_trichotomy e 0 with h2 | h2 | h2
    · exact Or.inr (Or.inl (Or.inr ⟨by rw [h]; simp, Or.inl (neg_pos.2 h2)⟩))
    · rcases lt_trichotomy f 0 with h3 | h3 | h3
      · exact Or.inr (Or.inl (Or.inr ⟨by rw [h]; simp, Or.inr ⟨by rw [h2]; simp, neg_pos.2 h3⟩⟩))
      · exact Or.inl (Or.inr ⟨h, h2, h3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, Or.inl h2⟩))
  · exact Or.inl (Or.inl (Or.inl h))

theorem dich {a b c : ℝ} (hc : c < 0) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inl (neg_pos.2 h))
  · rcases lt_trichotomy b 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨by rw [h]; simp, Or.inl (neg_pos.2 h2)⟩)
    · exact Or.inr (Or.inr ⟨by rw [h]; simp, Or.inr ⟨by rw [h2]; simp, neg_pos.2 hc⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
  · exact Or.inl (Or.inl h)

/-- The valley lemma: `u3 = s u4 + t u5` with `s, t > 0`, `s + t > 1` and `u4, u5` lex positive
forces `u3 > u4` or `u3 > u5`. -/
theorem lex_valley {s t a4 b4 c4 a5 b5 c5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h4 : LexPos3 a4 b4 c4) (h5 : LexPos3 a5 b5 c5) :
    LexPos3 ((s * a4 + t * a5) - a4) ((s * b4 + t * b5) - b4) ((s * c4 + t * c5) - c4) ∨
    LexPos3 ((s * a4 + t * a5) - a5) ((s * b4 + t * b5) - b5) ((s * c4 + t * c5) - c5) := by
  have hk : 0 < s + t - 1 := by linarith
  rcases lex_trich (a5 - a4) (b5 - b4) (c5 - c4) with hn | hn
  · left
    exact lp_congr (lp_add_nn (lp_smul hk h4) (nn_smul ht hn)) (by ring) (by ring) (by ring)
  · right
    have hn' : LexNN (a4 - a5) (b4 - b5) (c4 - c5) := by
      have e1 : -(a5 - a4) = a4 - a5 := by ring
      have e2 : -(b5 - b4) = b4 - b5 := by ring
      have e3 : -(c5 - c4) = c4 - c5 := by ring
      rwa [e1, e2, e3] at hn
    exact lp_congr (lp_add_nn (lp_smul hk h5) (nn_smul hs hn')) (by ring) (by ring) (by ring)


/-! ## facet lex signs at the axis view `(b, d, e) = (x2 - x1, x1 - x0, x1 - x6)` -/

theorem axf0 (F : S0xFac 9 s0x_S24 x) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 := by
  have e1 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; simp
  have e2 : ⟪F.N 0, x 1 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; simp
  have e3 : 0 < ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  exact lp_tie2 e1 e2 e3

theorem axf1 (F : S0xFac 9 s0x_S24 x) : FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 1 := by
  have ha : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  exact fd_of ha.le (fun h => absurd h ha.ne)

theorem axf5 (F : S0xFac 9 s0x_S24 x) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 5 := by
  have e1 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; simp
  have e2 : 0 < ⟪F.N 5, x 1 - x 0⟫ := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  exact lp_tie e1 e2

theorem axfB (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h2 : (2 : Fin 7) ∈ s0x_S24 t)
    (h1 : (1 : Fin 7) ∉ s0x_S24 t) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) t := by
  have ha : 0 < ⟪F.N t, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero t 2 h2]; linarith [F.neg t 1 h1]
  exact fu_of ha.le (fun h => absurd h ha.ne')

theorem axf2 (F : S0xFac 9 s0x_S24 x) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 2 :=
  axfB F 2 (by decide) (by decide)
theorem axf6 (F : S0xFac 9 s0x_S24 x) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 6 :=
  axfB F 6 (by decide) (by decide)
theorem axf7 (F : S0xFac 9 s0x_S24 x) : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 7 :=
  axfB F 7 (by decide) (by decide)

theorem axf4 (F : S0xFac 9 s0x_S24 x) (hn : ⟪F.N 4, x 2 - x 1⟫ ≤ 0) :
    FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 4 := by
  refine fd_of hn (fun _ => ?_)
  rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]

theorem axf3 (F : S0xFac 9 s0x_S24 x) :
    FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 3 ∨ FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 3 := by
  by_cases h : 0 < ⟪F.N 3, x 2 - x 1⟫
  · exact Or.inl (fu_of h.le (fun h0 => absurd h0 h.ne'))
  · refine Or.inr (fd_of (not_lt.1 h) (fun _ => ?_))
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem axf8 (F : S0xFac 9 s0x_S24 x) :
    FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 8 ∨ FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 8 := by
  have hc : ⟪F.N 8, x 1 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  exact dich hc

/-- `N4 . B <= 0` from `a + c >= 1` (this is `omega4 >= 0`). -/
theorem axn4 (F : S0xFac 9 s0x_S24 x) (hac : 1 ≤ oblX0 x 4 + oblX6 x 4) : ⟪F.N 4, x 2 - x 1⟫ ≤ 0 := by
  have e := b17_frep F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have hb : 0 < oblX2 x 4 := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have hk : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  rw [F.inner_sub]
  by_contra hcon
  push Not at hcon
  have hpos : 0 < F.f 4 (x 2) - F.f 4 (x 1) := by linarith
  nlinarith [mul_pos hb hpos, mul_nonneg hk.le (sub_nonneg.2 hac)]

/-! ## vertex comparisons at the axis view -/

theorem inner_B (F : S0xFac 9 s0x_S24 x) (l : Fin 7) :
    ⟪x l - x 1, x 2 - x 1⟫ =
      oblX0 x l * Gm x 0 1 + oblX2 x l * Gm x 1 1 + oblX6 x l * Gm x 1 2 := by
  rw [Cell2LC.hrep x F l]
  simp only [inner_add_left, real_inner_smul_left]
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := rfl
  have g11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := rfl
  have g21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm]; rfl
  rw [g01, g11, g21]

theorem sub_in (a b : Fin 7) (y : ℝ³) : ⟪x a, y⟫ - ⟪x b, y⟫ = ⟪x a - x b, y⟫ := (inner_sub_left _ _ _).symm

theorem ll_01 (h01 : Gm x 0 1 = 0) (hg : 0 < Gm x 0 0) :
    LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 1 := by
  have g00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := rfl
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := rfl
  have hA : x 1 - x 0 = -(x 0 - x 1) := by abel
  have e1 : ⟪x 1, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫ = 0 := by
    rw [sub_in, hA, inner_neg_left, g01, h01]; simp
  have e2 : 0 < ⟪x 1, x 1 - x 0⟫ - ⟪x 0, x 1 - x 0⟫ := by
    rw [sub_in, hA, inner_neg_left, inner_neg_right, neg_neg, g00]; exact hg
  exact lp_tie e1 e2

theorem ll_16 (h12 : Gm x 1 2 = 0) (hj : Gm x 0 2 < 0) :
    LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 1 6 := by
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := rfl
  have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := rfl
  have hA : x 1 - x 0 = -(x 0 - x 1) := by abel
  have e1 : ⟪x 6, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = 0 := by
    rw [sub_in, real_inner_comm, g12, h12]
  have e2 : 0 < ⟪x 6, x 1 - x 0⟫ - ⟪x 1, x 1 - x 0⟫ := by
    rw [sub_in, hA, inner_neg_right, real_inner_comm, g02]; linarith
  exact lp_tie e1 e2

theorem ll_6l (F : S0xFac 9 s0x_S24 x) (l : Fin 7) (hl : l ∉ ({0, 1, 6} : Finset (Fin 7)))
    (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) (hX : 0 < Gm x 1 1) :
    LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 6 l := by
  have hq : 0 < oblX2 x l := (Minimality.T24.M4.type24OfFac F).X2_pos (v := l) hl
  have g12 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm]; rfl
  have e : ⟪x l, x 2 - x 1⟫ - ⟪x 6, x 2 - x 1⟫ = oblX2 x l * Gm x 1 1 := by
    rw [sub_in, show x l - x 6 = (x l - x 1) - (x 6 - x 1) by abel, inner_sub_left, inner_B F l, g12, h01, h12]
    ring
  exact Or.inl (by simp only; rw [e]; exact mul_pos hq hX)

theorem gm_pos (F : S0xFac 9 s0x_S24 x) (i : Fin 3) : 0 < Gm x i i := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h := Gm_pd hE (Pi.single i 1) (by
    intro h; have := congrFun h i; simp at this)
  fin_cases i <;>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] using h

/-- valley: vertex 3 is above vertex 4 or above vertex 5 (lex). -/
theorem valley {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (b d e : ℝ³) (h04 : LL x b d e 0 4) (h05 : LL x b d e 0 5) :
    LL x b d e 4 3 ∨ LL x b d e 5 3 := by
  have lin : ∀ y : ℝ³, ⟪x 3, y⟫ - ⟪x 0, y⟫ = s * (⟪x 4, y⟫ - ⟪x 0, y⟫) + t * (⟪x 5, y⟫ - ⟪x 0, y⟫) := by
    intro y
    have := congrArg (fun v => ⟪v, y⟫) hx3
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    exact this
  rcases lex_valley hs ht hst h04 h05 with h | h
  · left
    refine lp_congr h ?_ ?_ ?_ <;> simp only [] <;> linarith [lin b, lin d, lin e]
  · right
    refine lp_congr h ?_ ?_ ?_ <;> simp only [] <;> linarith [lin b, lin d, lin e]


/-! ## the four rims -/

def axC1 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
def axC2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]
def axC3 : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def axC4 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem axC1_inj : Function.Injective axC1 := by decide
theorem axC2_inj : Function.Injective axC2 := by decide
theorem axC3_inj : Function.Injective axC3 := by decide
theorem axC4_inj : Function.Injective axC4 := by decide
theorem axC1_cyc : S0xCycUD s0x_S24 axC1 {0, 3, 5, 8} {1, 4} := by decide +kernel
theorem axC2_cyc : S0xCycUD s0x_S24 axC2 {0, 3, 5, 7} {1, 4, 8} := by decide +kernel
theorem axC3_cyc : S0xCycUD s0x_S24 axC3 {0, 2, 5, 6, 8} {1, 3, 4} := by decide +kernel
theorem axC4_cyc : S0xCycUD s0x_S24 axC4 {0, 2, 5, 6, 7} {1, 3, 8} := by decide +kernel
example : pairsRU 6 [(0, 1), (1, 2), (2, 3), (3, 4)] = true := by decide
example : pairsRU 6 [(0, 1), (1, 2), (2, 3), (5, 4)] = true := by decide

section closers
variable (F : S0xFac 9 s0x_S24 x)
local notation "VB" => (x 2 - x 1)
local notation "VD" => (x 1 - x 0)
local notation "VE" => (x 1 - x 6)

theorem ax_c1 (f0 : FU F VB VD VE 0) (f3 : FU F VB VD VE 3) (f5 : FU F VB VD VE 5) (f8 : FU F VB VD VE 8)
    (f1 : FD F VB VD VE 1) (f4 : FD F VB VD VE 4)
    (h01 : LL x VB VD VE 0 1) (h16 : LL x VB VD VE 1 6) : Gen.LexAny F := by
  refine gen_closer F axC1 (by norm_num) axC1_inj _ _ axC1_cyc VB VD VE ?_ ?_ [(0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h01
    · exact h16

theorem ax_c2 (f0 : FU F VB VD VE 0) (f3 : FU F VB VD VE 3) (f5 : FU F VB VD VE 5) (f7 : FU F VB VD VE 7)
    (f1 : FD F VB VD VE 1) (f4 : FD F VB VD VE 4) (f8 : FD F VB VD VE 8)
    (h01 : LL x VB VD VE 0 1) (h16 : LL x VB VD VE 1 6) (h63 : LL x VB VD VE 6 3) : Gen.LexAny F := by
  refine gen_closer F axC2 (by norm_num) axC2_inj _ _ axC2_cyc VB VD VE ?_ ?_ [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h01
    · exact h16
    · exact h63

theorem ax_c3 (f0 : FU F VB VD VE 0) (f2 : FU F VB VD VE 2) (f5 : FU F VB VD VE 5) (f6 : FU F VB VD VE 6)
    (f8 : FU F VB VD VE 8) (f1 : FD F VB VD VE 1) (f3 : FD F VB VD VE 3) (f4 : FD F VB VD VE 4)
    (h01 : LL x VB VD VE 0 1) (h16 : LL x VB VD VE 1 6) (h64 : LL x VB VD VE 6 4)
    (h : LL x VB VD VE 4 3 ∨ LL x VB VD VE 5 3) : Gen.LexAny F := by
  rcases h with h | h
  · refine gen_closer F axC3 (by norm_num) axC3_inj _ _ axC3_cyc VB VD VE ?_ ?_
      [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h01
      · exact h16
      · exact h64
      · exact h
  · refine gen_closer F axC3 (by norm_num) axC3_inj _ _ axC3_cyc VB VD VE ?_ ?_
      [(0, 1), (1, 2), (2, 3), (5, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h01
      · exact h16
      · exact h64
      · exact h

theorem ax_c4 (f0 : FU F VB VD VE 0) (f2 : FU F VB VD VE 2) (f5 : FU F VB VD VE 5) (f6 : FU F VB VD VE 6)
    (f7 : FU F VB VD VE 7) (f1 : FD F VB VD VE 1) (f3 : FD F VB VD VE 3) (f8 : FD F VB VD VE 8)
    (h01 : LL x VB VD VE 0 1) (h16 : LL x VB VD VE 1 6) (h63 : LL x VB VD VE 6 3) : Gen.LexAny F := by
  refine gen_closer F axC4 (by norm_num) axC4_inj _ _ axC4_cyc VB VD VE ?_ ?_ [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h01
    · exact h16
    · exact h63

end closers

/-- LL transitivity (lex-strict order of depths). -/
theorem ll_trans {b d e : ℝ³} {u v w : Fin 7} (h1 : LL x b d e u v) (h2 : LL x b d e v w) : LL x b d e u w :=
  lexLt3_trans h1 h2

/-- **Axis lex view, `i = k = 0` form**: `B ⟂ A, C` and `A . C < 0` (i.e. `Gm01 = Gm12 = 0 > Gm02`), the quad
relation and `a + c >= 1` give a generic lexicographic closed-cell leaf (views `B, -A, -C`). -/
theorem axis_lexAny0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hac : 1 ≤ oblX0 x 4 + oblX6 x 4)
    (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) (hj : Gm x 0 2 < 0) : Gen.LexAny F := by
  have hst := hst_of_fac F hx3 hs ht
  have hg := gm_pos F 0
  have hX := gm_pos F 1
  have l01 := ll_01 h01 hg
  have l16 := ll_16 h12 hj
  have l63 := ll_6l F 3 (by decide) h01 h12 hX
  have l64 := ll_6l F 4 (by decide) h01 h12 hX
  have l65 := ll_6l F 5 (by decide) h01 h12 hX
  have l04 := ll_trans (ll_trans l01 l16) l64
  have l05 := ll_trans (ll_trans l01 l16) l65
  have hv := valley hx3 hs ht hst _ _ _ l04 l05
  have f0 := axf0 F
  have f1 := axf1 F
  have f2 := axf2 F
  have f5 := axf5 F
  have f6 := axf6 F
  have f7 := axf7 F
  have f4 := axf4 F (axn4 F hac)
  rcases axf3 F with f3 | f3 <;> rcases axf8 F with f8 | f8
  · exact ax_c1 F f0 f3 f5 f8 f1 f4 l01 l16
  · exact ax_c2 F f0 f3 f5 f7 f1 f4 f8 l01 l16 l63
  · exact ax_c3 F f0 f2 f5 f6 f8 f1 f3 f4 l01 l16 l64 hv
  · exact ax_c4 F f0 f2 f5 f6 f7 f1 f3 f8 l01 l16 l63


/-! ## basic Gram facts -/

theorem gm_sym01 (x : Fin 7 → ℝ³) : Gm x 1 0 = Gm x 0 1 := by
  simpa using congr_fun (congr_fun (Gm_symm x) 0) 1

theorem m22_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hg := gm_pos F 0
  have hw : ![-Gm x 0 1, Gm x 0 0, (0 : ℝ)] ≠ 0 := by
    intro h; have := congrFun h 1; simp at this; linarith
  have h := Gm_pd hE _ hw
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have s02 : Gm x 2 0 = Gm x 0 2 := by simpa using congr_fun (congr_fun (Gm_symm x) 0) 2
  have s12 : Gm x 2 1 = Gm x 1 2 := by simpa using congr_fun (congr_fun (Gm_symm x) 1) 2
  rw [gm_sym01, s02, s12] at h
  have : 0 < Gm x 0 0 * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by nlinarith [h]
  exact pos_of_mul_pos_right this hg.le

/-- `a + c >= 1` from `CbarIn` (`omega4 > 0`). -/
theorem hac_of_cbar (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 1 ≤ oblX0 x 4 + oblX6 x 4 := by
  have h := hC.2.1
  have hb : 0 < oblX2 x 4 := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  unfold omega4 at h
  have := (div_pos_iff_of_pos_right hb).1 h
  linarith

theorem hac_yf (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 1 ≤ Yf x 4 0 + Yf x 4 2 := by
  obtain ⟨y0, -, y2⟩ := yf_obl F 4
  rw [y0, y2]; exact hac_of_cbar F hC

/-- `Gm`, `Yf` under the mirror `pi24`. -/
theorem gm_pi24_01 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
theorem gm_pi24_02 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, frameGram, pi24]
theorem gm_pi24_12 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
  simp [Gm, frameGram, pi24, real_inner_comm]

/-- **Axis lex view, mirror**: `Gm02 = Gm12 = 0 > Gm01`, `d + e >= 1`. -/
theorem axis_lexAny0_mirror (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hac : 1 ≤ Yf x 5 0 + Yf x 5 1)
    (h02 : Gm x 0 2 = 0) (h12 : Gm x 1 2 = 0) (hi : Gm x 0 1 < 0) : Gen.LexAny F := by
  apply lexAny_sym F
  obtain ⟨y0, y1, y2⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  obtain ⟨o0, -, o2⟩ := yf_obl (sym24 F) 4
  refine axis_lexAny0 (sym24 F) (s := t) (t := s) ?_ ht hs ?_ ?_ ?_ ?_
  · change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [add_comm]; exact hx3
  · rw [← o0, ← o2, y0, y2]; exact hac
  · rw [gm_pi24_01]; exact h02
  · rw [gm_pi24_12]; exact h12
  · rw [gm_pi24_02]; exact hi

/-! ## wiring -/

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem lex_not (hCR : CoreRestDomain x F s t) : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1

theorem hx3_of (hCR : CoreRestDomain x F s t) : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) :=
  hCR.2.2.2.2.2.2.1

theorem yf_pos (F : S0xFac 9 s0x_S24 x) :
    0 < Yf x 4 1 ∧ 0 < Yf x 4 2 ∧ 0 < Yf x 5 2 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨-, y1, y2⟩ := yf_obl F 4
  obtain ⟨-, -, z2⟩ := yf_obl F 5
  refine ⟨?_, ?_, ?_⟩
  · rw [y1]; exact T.X2_pos (v := 4) (by decide)
  · rw [y2]; exact T.X6_pos (v := 4) (by decide)
  · rw [z2]; exact T.X6_pos (v := 5) (by decide)

/-- On the flat strata (`G01 = G12 = 0`) the axis view closes whenever `Gm02 < 0`. -/
theorem axis_of_flatR (hCR : CoreRestDomain x F s t) (hfl : A8.FlatR x) (hj : Gm x 0 2 < 0) : False := by
  have h := hac_yf F (ChainTails3.cbarIn_of_coreRestDomain hCR)
  obtain ⟨y0, -, y2⟩ := yf_obl F 4
  rw [y0, y2] at h
  exact lex_not hCR (axis_lexAny0 F (hx3_of hCR) hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 h hfl.2.1 hfl.2.2 hj)

/-- `h012` on the flat strata `G01 = G12 = 0`: `mu = -G02 / g`. -/
theorem h012_flat (F : S0xFac 9 s0x_S24 x) (i : Fin 7) (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) :
    h012 x i = (Yf x i 0 + Yf x i 1) - Yf x i 2 * (-Gm x 0 2 / Gm x 0 0) := by
  have hM : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact (m22_pos F).ne'
  have hg := (gm_pos F 0).ne'
  have hX := (gm_pos F 1).ne'
  rw [h012_eq F hM, mu012_eq, h01, h12]
  congr 2
  field_simp
  ring

/-- **(3)** `C ∧ MixRB (L1a ∧ R1b) ∧ r > 1` is empty. -/
theorem rgt1Empty_mixRB : RGt1Empty MixRB := by
  intro x F s t hCR hB hr
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hfl : A8.FlatR x := (boxR1b_iff_flatR hCR hq).1 hB.2
  have hrn7 := (A11.rn7_of_L1a hCR hr hB.1).1
  have h4 : h012 x 4 < 1 := hrn7.2.2.2.2.2.2.2.2
  have hab : 1 < Yf x 4 0 + Yf x 4 1 := hB.1.2.1
  obtain ⟨-, hc, -⟩ := yf_pos F
  have hg := gm_pos F 0
  refine axis_of_flatR hCR hfl ?_
  by_contra hj
  push Not at hj
  rw [h012_flat F 4 hfl.2.1 hfl.2.2] at h4
  have : -Gm x 0 2 / Gm x 0 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  nlinarith [mul_nonneg hc.le (neg_nonneg.2 this)]

/-- **(4)** reduction: `TTB ∧ r > 1` is empty once its diagonal part `G02 = 0` is. -/
theorem rgt1Empty_ttb_of_diag (h : RGt1Empty (fun x F => TTB x F ∧ Gm x 0 2 = 0)) : RGt1Empty TTB := by
  intro x F s t hCR hB hr
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hfl : A8.FlatR x := (boxR1b_iff_flatR hCR hq).1 hB.2
  by_cases hj : Gm x 0 2 < 0
  · exact axis_of_flatR hCR hfl hj
  · have hO : Gm x 0 2 ≤ 0 := hCR.1.2.1
    exact h x F s t hCR ⟨hB, le_antisymm hO (not_lt.1 hj)⟩ hr

/-- Facts on the diagonal remainder `TTB ∧ r > 1 ∧ G02 = 0` (so `G01 = G02 = G12 = 0`). -/
theorem ttb_diag_facts (hCR : CoreRestDomain x F s t) (hB : TTB x F) (hr : 1 < Yf x 3 2)
    (hd : Gm x 0 2 = 0) :
    Gm x 0 1 = 0 ∧ Gm x 1 2 = 0 ∧ Yf x 5 0 + Yf x 5 2 = 1 ∧
    Gm x 0 0 = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 * Gm x 1 1 ∧
    Yf x 4 0 + Yf x 4 1 < 1 ∧ 1 ≤ Yf x 3 0 + Yf x 3 1 ∧ Yf x 4 0 < 1 ∧ Yf x 3 0 < 1 := by
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨hdf, h01, h12⟩ := (boxR1b_iff_flatR hCR hq).1 hB.2
  have hrn7 := ((A8.flat5 hCR hB.1).resolve_right (fun h => absurd hr (not_lt.2 h.1))).2
  have h4 : h012 x 4 < 1 := hrn7.2.2.2.2.2.2.2.2
  have h3 : 1 ≤ h012 x 3 := hrn7.2.2.2.2.2.2.2.1
  have h7 : ⟪F.N 7, V012 x⟫ = 0 := hrn7.2.1
  obtain ⟨hb, hc, hf⟩ := yf_pos F
  have z4 := h012_flat F 4 h01 h12
  have z3 := h012_flat F 3 h01 h12
  rw [hd] at z4 z3
  simp only [neg_zero, zero_div, mul_zero, sub_zero] at z4 z3
  have hab : Yf x 4 0 + Yf x 4 1 < 1 := by linarith
  have hpq : 1 ≤ Yf x 3 0 + Yf x 3 1 := by linarith
  have had : Yf x 5 0 < 1 := by linarith
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  -- `g = w X`
  have hp : 0 < Yf x 3 0 := by rw [y30]; exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hg : Gm x 0 0 = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 * Gm x 1 1 := by
    have fr := b17_frep F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide), ← y30, ← y31, ← y32] at fr
    have hk : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
    have hz : Gm x 1 1 * (F.f 7 (x 0) - F.f 7 (x 1)) + Gm x 0 0 * (0 - F.f 7 (x 1)) = 0 := by
      rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub,
        F.inner_sub, h01, F.zero 7 2 (by decide)] at h7
      linear_combination h7
    have key : -F.f 7 (x 1) * (Gm x 0 0 * Yf x 3 0 - (Yf x 3 1 + Yf x 3 2 - 1) * Gm x 1 1) = 0 := by
      linear_combination (Yf x 3 0) * hz + Gm x 1 1 * fr
    have key2 := (mul_eq_zero.1 key).resolve_left hk.ne'
    field_simp
    linarith
  -- `p < 1` from the quad relation at facet `126`
  have hpl : Yf x 3 0 < 1 := by
    have e := congrArg (fun y => ⟪F.N 5, y⟫) (hx3_of hCR)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
    have fr3 := b17_frep F 5 3
    have fr4 := b17_frep F 5 4
    have fr5 := b17_frep F 5 5
    simp only [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_zero, mul_zero, add_zero] at fr3 fr4 fr5
    obtain ⟨y40, -, -⟩ := yf_obl F 4
    obtain ⟨y50, -, -⟩ := yf_obl F 5
    have hk : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have eq : (Yf x 3 0 - 1) * F.f 5 (x 0) =
        (s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1)) * F.f 5 (x 0) := by
      rw [y30, y40, y50]; rw [fr3, fr4, fr5] at e; linear_combination e
    have := mul_right_cancel₀ hk.ne eq
    nlinarith [mul_pos hCR.2.2.2.2.1 (sub_pos.2 (show Yf x 4 0 < 1 by linarith)),
      mul_pos hCR.2.2.2.2.2.1 (sub_pos.2 had)]
  exact ⟨h01, h12, hdf, hg, hab, hpq, by linarith, hpl⟩

/-- **(5)** `BoxL1b ∧ r > 1` excludes `FlatL`: RN7 gives `h012(4) < 1`, `FlatL` gives `h012(4) = 1`. -/
theorem boxL1b_not_flatL (hCR : CoreRestDomain x F s t) (hL : BoxL1b x F) (hr : 1 < Yf x 3 2) :
    ¬ A8.FlatL x := by
  intro hf
  obtain ⟨hab, h02, h12⟩ := hf
  have hrn7 := ((A8.flat5 hCR hL).resolve_right (fun h => absurd hr (not_lt.2 h.1))).2
  have h4 : h012 x 4 < 1 := hrn7.2.2.2.2.2.2.2.2
  have hM : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact (m22_pos F).ne'
  rw [h012_eq F hM, mu012_eq, h02, h12] at h4
  simp at h4
  linarith

end Minimality.Axis24
