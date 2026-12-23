module

public import Minimality.Split38

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Minimality.A42lt Minimality.Split38
open Filter Topology

namespace Minimality.A49

variable {x : Fin 7 → ℝ³}

theorem lex_or (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inl (by linarith))
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inr ⟨by simp [ha], Or.inl (by linarith)⟩)
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · exact Or.inr (Or.inr ⟨by simp [ha], Or.inr ⟨by simp [hb], by linarith⟩⟩)
      · exfalso; simp [ha, hb, hc] at h
      · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩)
    · exact Or.inl (Or.inr ⟨ha, Or.inl hb⟩)
  · exact Or.inl (Or.inl ha)

/-! ## rims -/

def c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def c016435 : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def c01634 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]
def c0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
def c12346 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
theorem c01635_inj : Function.Injective c01635 := by decide
private theorem c016435_inj : Function.Injective c016435 := by decide
private theorem c01634_inj : Function.Injective c01634 := by decide
theorem c0164_inj : Function.Injective c0164 := by decide
theorem c12346_inj : Function.Injective c12346 := by decide
theorem c01635_cyc : S0xCycUD s0x_S24 c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide +kernel
private theorem c016435_cyc : S0xCycUD s0x_S24 c016435 {0, 2, 5, 6, 7, 8} {1, 3, 4} := by decide +kernel
private theorem c01634_cyc : S0xCycUD s0x_S24 c01634 {0, 2, 3, 5, 6, 7} {1, 4, 8} := by decide +kernel
theorem c0164_cyc : S0xCycUD s0x_S24 c0164 {0, 2, 3, 5, 6, 7, 8} {1, 4} := by decide +kernel
theorem c12346_cyc : S0xCycUD s0x_S24 c12346 {5, 7, 8} {0, 1, 2, 3, 4, 6} := by decide +kernel

private theorem cl01635 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g1 : FD F b d e 1) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g8 : FD F b d e 8)
    (l01 : LL x b d e 0 1) (l16 : LL x b d e 1 6) (l63 : LL x b d e 6 3) (l05 : LL x b d e 0 5) :
    Gen.LexAny F := by
  refine gen_closer F c01635 (by norm_num) c01635_inj _ _ c01635_cyc b d e ?_ ?_
    [(0, 1), (1, 2), (2, 3), (0, 4)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [l01, l16, l63, l05]

private theorem cl016435 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (f8 : FU F b d e 8) (g1 : FD F b d e 1) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (l01 : LL x b d e 0 1) (l16 : LL x b d e 1 6) (l64 : LL x b d e 6 4) (l05 : LL x b d e 0 5)
    (l53 : LL x b d e 5 3) : Gen.LexAny F := by
  refine gen_closer F c016435 (by norm_num) c016435_inj _ _ c016435_cyc b d e ?_ ?_
    [(0, 1), (1, 2), (2, 3), (0, 5), (5, 4)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [l01, l16, l64, l05, l53]

private theorem cl01634 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f7 : FU F b d e 7) (g1 : FD F b d e 1) (g4 : FD F b d e 4) (g8 : FD F b d e 8)
    (l01 : LL x b d e 0 1) (l16 : LL x b d e 1 6) (l63 : LL x b d e 6 3) (l04 : LL x b d e 0 4) :
    Gen.LexAny F := by
  refine gen_closer F c01634 (by norm_num) c01634_inj _ _ c01634_cyc b d e ?_ ?_
    [(0, 1), (1, 2), (2, 3), (0, 4)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [l01, l16, l63, l04]

private theorem cl0164 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f3 : FU F b d e 3) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f7 : FU F b d e 7) (f8 : FU F b d e 8) (g1 : FD F b d e 1) (g4 : FD F b d e 4)
    (l01 : LL x b d e 0 1) (l16 : LL x b d e 1 6) (l64 : LL x b d e 6 4) : Gen.LexAny F := by
  refine gen_closer F c0164 (by norm_num) c0164_inj _ _ c0164_cyc b d e ?_ ?_
    [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [l01, l16, l64]

/-! ## facet values -/

section fv
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem nvv (t : Fin 9) (a b : Fin 7) : ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) := (F.hN t _ _).symm

theorem depBB (v : Fin 7) :
    ⟪x v - x 1, x 2 - x 1⟫ = Yf x v 0 * (-gI x) + Yf x v 1 * gX x + Yf x v 2 * (-gK x) := by
  rw [hxY F v]
  simp only [inner_add_left, real_inner_smul_left]
  unfold gI gX gK
  rw [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  ring

theorem n4B_neg (hl : 0 < omega4 x) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have hb : 0 < Yf x 4 1 := (yf_pos' F 4 (by decide)).2.1
  have hlb := l_mul_b F (x := x)
  have e := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have h1 := F.neg 4 1 (by decide)
  rw [nvv F 4 2 1]
  have : Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) = F.f 4 (x 1) * (omega4 x * Yf x 4 1) := by
    rw [hlb]; linarith
  have h2 : (F.f 4 (x 2) - F.f 4 (x 1)) = F.f 4 (x 1) * omega4 x := by
    have := this; field_simp at this ⊢; linarith only [this]
  rw [h2]; exact mul_neg_of_neg_of_pos h1 hl

end fv

theorem ik_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    gI x ≤ gK x := by
  rcases high38_reduce_h38 hF hO with h | h | h
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1

private theorem ipx' (v : Fin 7) (y : ℝ³) : ⟪x v, y⟫ = ⟪x v - x 1, y⟫ + ⟪x 1, y⟫ := by
  rw [inner_sub_left]; ring

/-! ## sec. 2: `k = 0`, `j > 0` (view `B, -A, -C`) -/

theorem k0_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (hk : gK x = 0) (hj : 0 < gJ x) (heq : Yf x 5 1 < Yf x 3 1) (hik : gI x ≤ gK x) :
    Gen.LexAny F := by
  have hO1 : OB1 x := (h38_dom hF).1
  have hi0 : gI x = 0 := le_antisymm (hik.trans hk.le) (gI_nn hO1)
  have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF)).2.1
  have hg := gG_pos F (x := x)
  have hX := gX_pos F (x := x)
  have hq3 := (yf_pos' F 3 (by decide)).2.1
  have hb4 := (yf_pos' F 4 (by decide)).2.1
  have he5 := (yf_pos' F 5 (by decide)).2.1
  -- depths in the first direction `B`
  have dB0 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by have := hi0; unfold gI at this; linarith
  have dB6 : ⟪x 6 - x 1, x 2 - x 1⟫ = 0 := by
    have := hk; unfold gK at this; rw [real_inner_comm]; linarith
  have dB3 : ⟪x 3 - x 1, x 2 - x 1⟫ = Yf x 3 1 * gX x := by rw [depBB F 3, hi0, hk]; ring
  have dB4 : ⟪x 4 - x 1, x 2 - x 1⟫ = Yf x 4 1 * gX x := by rw [depBB F 4, hi0, hk]; ring
  have dB5 : ⟪x 5 - x 1, x 2 - x 1⟫ = Yf x 5 1 * gX x := by rw [depBB F 5, hi0, hk]; ring
  have d11 : ⟪x 1 - x 1, x 2 - x 1⟫ = 0 := by simp
  have hneg : x 1 - x 0 = -(x 0 - x 1) := by abel
  have hd2 : ⟪x 1 - x 0, x 1 - x 0⟫ = gG x := by
    rw [hneg, inner_neg_left, inner_neg_right]; unfold gG; ring
  have hd6 : ⟪x 6 - x 1, x 1 - x 0⟫ = gJ x := by
    rw [hneg, inner_neg_right, real_inner_comm]; unfold gJ; ring
  have d01 : ⟪x 0 - x 1, x 1 - x 0⟫ = -gG x := by
    rw [hneg, inner_neg_right]; unfold gG; ring
  -- LL facts
  have l01 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 1 := by
    refine ll_of_eq_lt ?_ ?_
    · linarith [ipx' (x := x) 0 (x 2 - x 1), dB0]
    · rw [ipx' 0, ipx' 1 (x 1 - x 0)]
      have : ⟪x 1 - x 1, x 1 - x 0⟫ = 0 := by simp
      rw [this, d01]; linarith
  have l16 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 1 6 := by
    refine ll_of_eq_lt ?_ ?_
    · linarith [ipx' (x := x) 6 (x 2 - x 1), dB6]
    · rw [ipx' 1, ipx' 6 (x 1 - x 0)]
      have : ⟪x 1 - x 1, x 1 - x 0⟫ = 0 := by simp
      rw [this, hd6]; linarith
  have l63 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 6 3 := by
    refine ll_of_lt ?_
    rw [ipx' 6, ipx' 3, dB6, dB3]; linarith only [mul_pos hq3 hX, hq3, hX]
  have l64 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 6 4 := by
    refine ll_of_lt ?_
    rw [ipx' 6, ipx' 4, dB6, dB4]; linarith only [mul_pos hb4 hX, hb4, hX]
  have l05 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 5 := by
    refine ll_of_lt ?_
    rw [ipx' 0, ipx' 5, dB0, dB5]; linarith only [mul_pos he5 hX, he5, hX]
  have l04 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 4 := by
    refine ll_of_lt ?_
    rw [ipx' 0, ipx' 4, dB0, dB4]; linarith only [mul_pos hb4 hX, hb4, hX]
  have l53 : LL x (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 5 3 := by
    refine ll_of_lt ?_
    rw [ipx' 5, ipx' 3, dB5, dB3]; linarith only [mul_pos (sub_pos.2 heq) hX, heq, hX]
  -- facet signs
  have n0 : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 0 := by
    unfold FU
    rw [nvv F 0 2 1, nvv F 0 1 0, nvv F 0 1 6]
    have a := F.zero 0 2 (by decide); have b := F.zero 0 1 (by decide); have c := F.zero 0 0 (by decide)
    exact lp_tie2 (by linarith) (by linarith) (by linarith [F.neg 0 6 (by decide)])
  have n2 : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 2 := by
    unfold FU
    rw [nvv F 2 2 1]
    exact lp_pos (by linarith [F.zero 2 2 (by decide), F.neg 2 1 (by decide)])
  have n5 : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 5 := by
    unfold FU
    rw [nvv F 5 2 1, nvv F 5 1 0]
    exact lp_tie (by linarith [F.zero 5 2 (by decide), F.zero 5 1 (by decide)])
      (by linarith [F.zero 5 1 (by decide), F.neg 5 0 (by decide)])
  have n6 : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 6 := by
    unfold FU
    rw [nvv F 6 2 1]
    exact lp_pos (by linarith [F.zero 6 2 (by decide), F.neg 6 1 (by decide)])
  have n7 : FU F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 7 := by
    unfold FU
    rw [nvv F 7 2 1]
    exact lp_pos (by linarith [F.zero 7 2 (by decide), F.neg 7 1 (by decide)])
  have m1 : FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 1 := by
    unfold FD
    rw [nvv F 1 2 1]
    exact lp_pos (by linarith [F.zero 1 1 (by decide), F.neg 1 2 (by decide)])
  have m4 : FD F (x 2 - x 1) (x 1 - x 0) (x 1 - x 6) 4 := by
    unfold FD
    exact lp_pos (by linarith [n4B_neg F hl])
  have o3 := lex_or ⟪F.N 3, x 2 - x 1⟫ ⟪F.N 3, x 1 - x 0⟫ ⟪F.N 3, x 1 - x 6⟫
    (Or.inr (Or.inl (by
      rw [nvv F 3 1 0, F.zero 3 0 (by decide)]
      linarith [F.neg 3 1 (by decide)])))
  have o8 := lex_or ⟪F.N 8, x 2 - x 1⟫ ⟪F.N 8, x 1 - x 0⟫ ⟪F.N 8, x 1 - x 6⟫
    (Or.inr (Or.inr (by
      rw [nvv F 8 1 6, F.zero 8 6 (by decide)]
      linarith [F.neg 8 1 (by decide)])))
  rcases o3 with u3 | d3 <;> rcases o8 with u8 | d8
  · exact cl0164 F _ _ _ n0 n2 u3 n5 n6 n7 u8 m1 m4 l01 l16 l64
  · exact cl01634 F _ _ _ n0 n2 u3 n5 n6 n7 m1 m4 d8 l01 l16 l63 l04
  · exact cl016435 F _ _ _ n0 n2 n5 n6 n7 u8 m1 d3 m4 l01 l16 l64 l05 l53
  · exact cl01635 F _ _ _ n0 n2 n5 n6 n7 m1 d3 m4 d8 l01 l16 l63 l05

/-! ## the residues and the wrapper -/

/-- Astra's double tie (8) at `t = 1` on a `PltLeft` point: `D . u = 0` and `v . u = 0`, with `u = x3 - x5`,
`v = x3 - x4`, `D = x4 - x6`.  The extra necessary rows `v.D <= 0`, `v.A <= 0` of the A49 text are hand claims and are
NOT part of this predicate (adding them would weaken the residue). -/
def DoubleTie8 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 6, x 3 - x 5⟫ = 0 ∧ ⟪x 3 - x 4, x 3 - x 5⟫ = 0

/-- Section 1 of A49 (hand, NOT formalized here): on `PltLeft`, `t >= 1` forces `t = 1` and the double tie (8). -/
def Sec1Claim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → 1 ≤ t → t = 1 ∧ DoubleTie8 x

/-- Residue R1: the `t = 1` double tie. -/
def ResDoubleTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → t = 1 → DoubleTie8 x → False

/-- Residue R2: `t < 1`, diagonal Gram matrix `i = j = k = 0`. -/
def ResDiag : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → t < 1 →
    gI x = 0 → gJ x = 0 → gK x = 0 → False

/-- Residue R3: `t < 1`, `k > 0` (then `i > 0` by the A44 cut and `j >= kL > 0` by (9); the rows (10), (11) of A49
section 3 are necessary conditions there, not used). -/
def ResPos : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → t < 1 → 0 < gK x → False

theorem pltLeft_of (h1 : Sec1Claim) (r1 : ResDoubleTie) (r2 : ResDiag) (r3 : ResPos)
    (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (h : PltLeft x F s t) : False := by
  rcases le_or_gt 1 t with ht | ht
  · obtain ⟨h1t, h8⟩ := h1 x F s t h ht
    exact r1 x F s t h h1t h8
  · rcases (gK_nn h.1.dom.1).lt_or_eq with hk | hk
    · exact r3 x F s t h ht hk
    · have hik := ik_h38 h.1 h.2.1
      have hi0 : gI x = 0 := le_antisymm (hik.trans hk.symm.le) (gI_nn h.1.dom.1)
      rcases (gJ_nn h.1.dom.1).lt_or_eq with hj | hj
      · exact h38_hnl h.1 (k0_lexAny F h.1 hk.symm hj (eq_fr F h.1 h.2.1).1 hik)
      · exact r2 x F s t h ht hi0 hj.symm hk.symm

end Minimality.A49
