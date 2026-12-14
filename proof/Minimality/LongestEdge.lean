module

public import Minimality.G12CellLetters
public import Minimality.G13Letter635

@[expose] public section

/-!
# LongestEdge: foot-inside for a longest edge, and general automatic-sign rules (A402)

* `Longest A B C`: chord `A-B` is a longest edge of triangle `A B C`.
* `lam_of_longest`: distinct points, `Longest A B C` give `0 < footLam A B C < 1` (any real inner product space).
* `longest_trichotomy`: one of the three chords of any triangle is longest.
* `lam_of_obtuse_apex`: `<A-C, B-C> <= 0`, `A != C`, `B != C` give `0 < lam < 1`; `ob1_foot_*`: the three frame
  facets 012, 016, 126 under `OB1` (apex 1).
* `foot_up_of_apex` (rule U3) / `foot_down_of_chord` (rule U2) for any `S0xFac`.  Sign convention of the tree:
  `m = footVec a b c`; `<N_t, m> < 0` for U3, `0 < <N_t, m>` for U2 (these are `inner_foot_neg/pos` of
  `G11bT3Letter`, there stated for `s0x_S24` only; here for every `S`).
* `Res*c` / `res*_of_longest`: each letter residue without its `lam` conjuncts, given a longest-edge hypothesis.
-/

namespace Minimality.LongestEdge

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Kenobi Minimality.G11bT3Letter Minimality.G12CellLetters Minimality.G13Letter635
open Minimality.TailR0Cells

/-- Chord `A-B` is a longest edge of the triangle `A B C`. -/
def Longest {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A B C : V) : Prop :=
  ‖A - C‖ ^ 2 ≤ ‖A - B‖ ^ 2 ∧ ‖B - C‖ ^ 2 ≤ ‖A - B‖ ^ 2

theorem lam_of_longest {A B C : ℝ³}
    (hl : Longest A B C) (hAC : A ≠ C) (hBC : B ≠ C) :
    0 < footLam A B C ∧ footLam A B C < 1 := by
  obtain ⟨h1, h2⟩ := hl
  have pAC : 0 < ‖A - C‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hAC); positivity
  have pBC : 0 < ‖B - C‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hBC); positivity
  have hD : 0 < ⟪A - B, A - B⟫ := by
    rw [real_inner_self_eq_norm_sq]; linarith
  have e1 : ‖A - B‖ ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * ⟪A - C, B - C⟫ := by
    have : A - B = (A - C) - (B - C) := by abel
    rw [this, norm_sub_sq_real]; ring
  have e2 : ⟪A - C, A - B⟫ = ‖A - C‖ ^ 2 - ⟪A - C, B - C⟫ := by
    have : A - B = (A - C) - (B - C) := by abel
    rw [this, inner_sub_right, real_inner_self_eq_norm_sq]
  have e3 : ⟪A - B, A - B⟫ = ‖A - B‖ ^ 2 := real_inner_self_eq_norm_sq _
  unfold footLam
  constructor
  · apply div_pos _ hD
    nlinarith
  · rw [div_lt_one hD, e2, e3]
    nlinarith

theorem longest_trichotomy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A B C : V) :
    Longest A B C ∨ Longest B C A ∨ Longest C A B := by
  unfold Longest
  have h1 : ‖B - A‖ ^ 2 = ‖A - B‖ ^ 2 := by rw [norm_sub_rev]
  have h2 : ‖C - B‖ ^ 2 = ‖B - C‖ ^ 2 := by rw [norm_sub_rev]
  have h3 : ‖C - A‖ ^ 2 = ‖A - C‖ ^ 2 := by rw [norm_sub_rev]
  simp only [h1, h2, h3]
  generalize ‖A - B‖ ^ 2 = p
  generalize ‖B - C‖ ^ 2 = r
  generalize ‖A - C‖ ^ 2 = q
  rcases le_total q p with a | a <;> rcases le_total r p with b | b <;> rcases le_total q r with c | c <;>
    first
    | exact Or.inl ⟨a, b⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Obtuse (or right) angle at the apex `C` gives foot-inside for the opposite chord. -/
theorem lam_of_obtuse_apex {A B C : ℝ³}
    (h : ⟪A - C, B - C⟫ ≤ 0) (hAC : A ≠ C) (hBC : B ≠ C) :
    0 < footLam A B C ∧ footLam A B C < 1 := by
  have pAC : 0 < ‖A - C‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hAC); positivity
  have pBC : 0 < ‖B - C‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hBC); positivity
  have hAB : A - B = (A - C) - (B - C) := by abel
  have e1 : ⟪A - B, A - B⟫ = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * ⟪A - C, B - C⟫ := by
    rw [real_inner_self_eq_norm_sq, hAB, norm_sub_sq_real]; ring
  have e2 : ⟪A - C, A - B⟫ = ‖A - C‖ ^ 2 - ⟪A - C, B - C⟫ := by
    rw [hAB, inner_sub_right, real_inner_self_eq_norm_sq]
  have hD : 0 < ⟪A - B, A - B⟫ := by rw [e1]; linarith
  unfold footLam
  refine ⟨div_pos (by rw [e2]; linarith) hD, ?_⟩
  rw [div_lt_one hD, e2, e1]
  linarith

/-- `OB1` at vertex 1: facet 012, chord 0-2, apex 1. -/
theorem ob1_foot_012 {x : Fin 7 → ℝ³} (hO : OB1 x) (hinj : Function.Injective x) :
    0 < footLam (x 0) (x 2) (x 1) ∧ footLam (x 0) (x 2) (x 1) < 1 :=
  lam_of_obtuse_apex hO.1 (hinj.ne (by decide)) (hinj.ne (by decide))

/-- `OB1` at vertex 1: facet 016, chord 0-6, apex 1. -/
theorem ob1_foot_016 {x : Fin 7 → ℝ³} (hO : OB1 x) (hinj : Function.Injective x) :
    0 < footLam (x 0) (x 6) (x 1) ∧ footLam (x 0) (x 6) (x 1) < 1 :=
  lam_of_obtuse_apex hO.2.1 (hinj.ne (by decide)) (hinj.ne (by decide))

/-- `OB1` at vertex 1: facet 126, chord 2-6, apex 1. -/
theorem ob1_foot_126 {x : Fin 7 → ℝ³} (hO : OB1 x) (hinj : Function.Injective x) :
    0 < footLam (x 2) (x 6) (x 1) ∧ footLam (x 2) (x 6) (x 1) < 1 :=
  lam_of_obtuse_apex hO.2.2 (hinj.ne (by decide)) (hinj.ne (by decide))

/-! ### Rules U2 / U3 for any facet family -/

section Rules
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

theorem innerFoot_gen' (F : S0xFac m S x) (t : Fin m) (a b c : Fin n) :
    ⟪F.N t, footVec (x a) (x b) (x c)⟫ =
      (1 - footLam (x a) (x b) (x c)) * (F.f t (x a) - F.f t (x c)) +
        footLam (x a) (x b) (x c) * (F.f t (x b) - F.f t (x c)) := by
  unfold footVec
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- **Rule U3.**  `0 < lam < 1`, apex `c` on facet `t`, chord end `a` or `b` off `t`: `<N_t, m> < 0`
(no hypothesis that `t` is a triangle; `t = f` itself is excluded since `a, b in f`). -/
theorem foot_up_of_apex (F : S0xFac m S x) {t : Fin m} {a b c : Fin n}
    (h0 : 0 < footLam (x a) (x b) (x c)) (h1 : footLam (x a) (x b) (x c) < 1)
    (hc : c ∈ S t) (hab : a ∉ S t ∨ b ∉ S t) :
    ⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0 := by
  rw [innerFoot_gen', F.zero t c hc]
  have a1 : 0 < 1 - footLam (x a) (x b) (x c) := by linarith
  have ha := F.le t a
  have hb := F.le t b
  rcases hab with h | h
  · have := F.neg t a h
    nlinarith [mul_pos a1 (neg_pos.2 this), mul_nonneg h0.le (neg_nonneg.2 hb)]
  · have := F.neg t b h
    nlinarith [mul_pos h0 (neg_pos.2 this), mul_nonneg a1.le (neg_nonneg.2 ha)]

/-- **Rule U2.**  A facet `t` containing the chord `a, b` but not the apex `c` (e.g. the facet across the
chord): `0 < <N_t, m>`.  No `lam` hypothesis. -/
theorem foot_down_of_chord (F : S0xFac m S x) {t : Fin m} {a b c : Fin n}
    (ha : a ∈ S t) (hb : b ∈ S t) (hc : c ∉ S t) :
    0 < ⟪F.N t, footVec (x a) (x b) (x c)⟫ := by
  rw [innerFoot_gen', F.zero t a ha, F.zero t b hb]
  have := F.neg t c hc
  nlinarith

end Rules

/-! ### Letter residues without the `lam` conjuncts -/

/-- `ResL1` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResL1c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 3) rim1_1 ∨
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 4) rim1_2 ∨
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 4) rim1_3 ∨
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 4) rim1_4 ∨
    CaseRes F 2 5 3 {2} {0, 1, 4, 5} (N := 5) rim1_5)

theorem resL1_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 2) (x 5) (x 3)) (h : ResL1c F) : ResL1 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResL1: chord 2-5, apex 3

/-- `ResL2` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResL2c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 4 6 0 {8} {5, 6, 7} (N := 3) rim2_1 ∨
    CaseRes F 4 6 0 {8} {5, 6, 7} (N := 4) rim2_2 ∨
    CaseRes F 4 6 0 {8} {5, 6, 7} (N := 4) rim2_3 ∨
    CaseRes F 4 6 0 {8} {5, 6, 7} (N := 5) rim2_4)

theorem resL2_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 4) (x 6) (x 0)) (h : ResL2c F) : ResL2 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResL2: chord 4-6, apex 0

/-- `ResL3` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResL3c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 3) rim3_1 ∨
    CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 4) rim3_2 ∨
    CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 4) rim3_3 ∨
    CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 4) rim3_4 ∨
    CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 5) rim3_5 ∨
    CaseRes F 3 6 4 {7} {0, 1, 2, 5, 6} (N := 5) rim3_6)

theorem resL3_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 3) (x 6) (x 4)) (h : ResL3c F) : ResL3 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResL3: chord 3-6, apex 4

/-- `ResA1` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResA1c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 3) rimA1_1 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 3) rimA1_2 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_3 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_4 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_5)

theorem resA1_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 4) (x 6) (x 3)) (h : ResA1c F) : ResA1 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResA1: chord 4-6, apex 3

/-- `ResA2` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResA2c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 2 5 0 {6} {5, 7, 8} (N := 3) rimA2_1 ∨
    CaseRes F 2 5 0 {6} {5, 7, 8} (N := 4) rimA2_2)

theorem resA2_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 2) (x 5) (x 0)) (h : ResA2c F) : ResA2 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResA2: chord 2-5, apex 0

/-- `ResA3` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResA3c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 0 4 6 {3} {0, 2, 6} (N := 4) rimA3_1 ∨
    CaseRes F 0 4 6 {3} {0, 2, 6} (N := 5) rimA3_2)

theorem resA3_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 0) (x 4) (x 6)) (h : ResA3c F) : ResA3 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResA3: chord 0-4, apex 6

/-- `ResB1` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResB1c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 2 3 5 {7} {0, 1, 4, 5, 8} (N := 4) rimB1_1)

theorem resB1_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 2) (x 3) (x 5)) (h : ResB1c F) : ResB1 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResB1: chord 2-3, apex 5

/-- `ResC1` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResC1c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 3 6 2 {8} {1, 3, 4} (N := 3) rimC1_1 ∨
    CaseRes F 3 6 2 {8} {1, 3, 4} (N := 4) rimC1_2)

theorem resC1_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 3) (x 6) (x 2)) (h : ResC1c F) : ResC1 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResC1: chord 3-6, apex 2

/-- `ResC2` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def ResC2c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
   (CaseRes F 3 4 6 {3} {0, 2, 6} (N := 4) rimC2_1)

theorem resC2_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 3) (x 4) (x 6)) (h : ResC2c F) : ResC2 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- ResC2: chord 3-4, apex 6

/-- `Res635` without the `0 < lam < 1` conjuncts (they follow from a longest-edge hypothesis). -/
def Res635c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ((⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧ Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (rim635_1 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_2 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      0 < ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_3 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_4 i), footVec (x 3) (x 5) (x 2)⟫) 0)) ∨
   (0 < ⟪F.N 1, footVec (x 3) (x 5) (x 2)⟫ ∧ 0 < ⟪F.N 4, footVec (x 3) (x 5) (x 2)⟫ ∧
      ⟪F.N 8, footVec (x 3) (x 5) (x 2)⟫ < 0 ∧
      IsCyclicUnimodal (skipAt (fun i => ⟪x (rim635_5 i), footVec (x 3) (x 5) (x 2)⟫) 0)))

theorem res635_of_longest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hl : Longest (x 3) (x 5) (x 2)) (h : Res635c F) : Res635 F := by
  have hinj := inj_of_fac24 F
  have := lam_of_longest hl (hinj.ne (by decide)) (hinj.ne (by decide))
  exact ⟨this.1, this.2, h⟩
-- Res635: chord 3-5, apex 2

end Minimality.LongestEdge
