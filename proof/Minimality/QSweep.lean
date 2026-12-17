module

public import Minimality.R16Lex
public import Minimality.RimOrder
public import Minimality.RimFromSigns
public import Minimality.A580Kill

/-!
# QSweep: Astra A5 section 3, the quad sweep on the `a, d > 1` corner (branch #7)

Pencil `w = α M + β N` (`M = x4 - x0`, `N = x5 - x0`, `α, β > 0`) in the plane of the quad `0345`.
Depths `H = z2 - z6`, `L = z5 - z2`, `R' = z4 - z6`.  At a level point `H(w) = 0` with `H(M) ≠ 0` and
`L(w) ≠ 0 ∨ R'(w) ≠ 0` the lex view `(w, ±M, ±(x1 - x0))` is a `Gen.LexAny` leaf (`quadLevel_lexAny`):
`H` is decided at level 1 (either sign), quad vertex pairs at level 0 or 1 (`w, M` span the quad plane), and the
quad `0345` at level 2 (`±(x1 - x0)` picks the rim `2-5-3-4-6` or `2-5-0-4-6`).  The two-tilt rules:
`H > 0, L > 0` or `H < 0, R' > 0`: larger center; `H < 0, L < 0` or `H > 0, R' < 0`: smaller center.
`quadSweep_lexAny`: the corner form (`a, d > 1`, `s, t ≤ 1`, guard (16), `H(M) < 0 < H(N)`).
Companion: `hHM_of_rows` (left box row + mirror of (10) + hole row `z0 ≤ z5` at `w(o)` + OB1 `j, k ≥ 0` + guard
(17) ⇒ `H(M) < 0`), `hHN_of_rows` (mirror ⇒ `H(N) > 0`); pure core `hM_neg_core`.  Satisfiable: the core at
`α = β = 1/20, b = c = e = 1, f = 1/10, o = 2, l4 = 60/41, h4 = 22/41, g = X = 1, Y = 2, i = j = k = 0`.
-/

@[expose] public section

namespace Minimality.QSweep

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView126
open Minimality.LexCell Minimality.GenRev Minimality.R16Lex

/-! ### 1. Five-cycle order rules (any linear order) -/

theorem qzmod5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem z5_11 : (1 : ZMod 5) + 1 = 2 := by decide
theorem z5_12 : (1 : ZMod 5) + 2 = 3 := by decide
theorem z5_13 : (1 : ZMod 5) + 3 = 4 := by decide
theorem z5_14 : (1 : ZMod 5) + 4 = 0 := by decide
theorem z5_21 : (2 : ZMod 5) + 1 = 3 := by decide
theorem z5_22 : (2 : ZMod 5) + 2 = 4 := by decide
theorem z5_23 : (2 : ZMod 5) + 3 = 0 := by decide
theorem z5_24 : (2 : ZMod 5) + 4 = 1 := by decide
theorem z5_31 : (3 : ZMod 5) + 1 = 4 := by decide
theorem z5_32 : (3 : ZMod 5) + 2 = 0 := by decide
theorem z5_33 : (3 : ZMod 5) + 3 = 1 := by decide
theorem z5_34 : (3 : ZMod 5) + 4 = 2 := by decide
theorem z5_41 : (4 : ZMod 5) + 1 = 0 := by decide
theorem z5_42 : (4 : ZMod 5) + 2 = 1 := by decide
theorem z5_43 : (4 : ZMod 5) + 3 = 2 := by decide
theorem z5_44 : (4 : ZMod 5) + 4 = 3 := by decide

section Rules
variable {α : Type*} [LinearOrder α]

theorem robL1 {z : ZMod 5 → α} (hc : z 3 < z 2) (h1 : z 4 < z 0) (h2 : z 0 < z 1) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robL2 {z : ZMod 5 → α} (hc : z 1 < z 2) (h1 : z 4 < z 0) (h2 : z 0 < z 1) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robL3 {z : ZMod 5 → α} (hc : z 3 < z 2) (h1 : z 0 < z 4) (h2 : z 4 < z 3) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robL4 {z : ZMod 5 → α} (hc : z 1 < z 2) (h1 : z 0 < z 4) (h2 : z 4 < z 3) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robS1 {z : ZMod 5 → α} (hc : z 2 < z 3) (h1 : z 1 < z 0) (h2 : z 0 < z 4) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robS2 {z : ZMod 5 → α} (hc : z 2 < z 1) (h1 : z 1 < z 0) (h2 : z 0 < z 4) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robS3 {z : ZMod 5 → α} (hc : z 2 < z 3) (h1 : z 3 < z 4) (h2 : z 4 < z 0) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

theorem robS4 {z : ZMod 5 → α} (hc : z 2 < z 1) (h1 : z 3 < z 4) (h2 : z 4 < z 0) : RobUniO z := by
  intro B b c d hb hbc hcd hd
  interval_cases d <;> interval_cases c <;> interval_cases b <;>
  rcases qzmod5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_ofNat, Nat.cast_one, zero_add, z5_11, z5_12, z5_13, z5_14, z5_21, z5_22, z5_23,
    z5_24, z5_31, z5_32, z5_33, z5_34, z5_41, z5_42, z5_43, z5_44] <;>
  rintro ⟨_, _, _, _⟩ <;> order

/-- Rim positions `0:x2, 1:x5, 2:center, 3:x4, 4:x6`.  Larger center (`> min (z4, z5)`):
`H > 0, L > 0` or `H < 0, R' > 0` give `RobUniO`. -/
theorem rob_larger {z : ZMod 5 → α} (hc : z 3 < z 2 ∨ z 1 < z 2)
    (hR : (z 4 < z 0 ∧ z 0 < z 1) ∨ (z 0 < z 4 ∧ z 4 < z 3)) : RobUniO z := by
  rcases hc with hc | hc <;> rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact robL1 hc h1 h2
  · exact robL3 hc h1 h2
  · exact robL2 hc h1 h2
  · exact robL4 hc h1 h2

/-- Smaller center (`< max (z4, z5)`): `H < 0, L < 0` or `H > 0, R' < 0` give `RobUniO`. -/
theorem rob_smaller {z : ZMod 5 → α} (hc : z 2 < z 3 ∨ z 2 < z 1)
    (hR : (z 1 < z 0 ∧ z 0 < z 4) ∨ (z 3 < z 4 ∧ z 4 < z 0)) : RobUniO z := by
  rcases hc with hc | hc <;> rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact robS1 hc h1 h2
  · exact robS3 hc h1 h2
  · exact robS2 hc h1 h2
  · exact robS4 hc h1 h2

end Rules

/-! ### 2. Lex comparisons -/

theorem toLex_lt_iff (p q b d1 d2 : ℝ³) :
    toLex (⟪p, b⟫, toLex (⟪p, d1⟫, ⟪p, d2⟫)) < toLex (⟪q, b⟫, toLex (⟪q, d1⟫, ⟪q, d2⟫)) ↔
      LexPos3 ⟪q - p, b⟫ ⟪q - p, d1⟫ ⟪q - p, d2⟫ := by
  simp only [inner_sub_left, LexPos3, Prod.Lex.lt_iff, ofLex_toLex]
  constructor <;> intro h <;> rcases h with h | ⟨h1, h | ⟨h2, h⟩⟩ <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Two-level lex positivity. -/
def QP2 (a b : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < b)

/-- `QP2` of the depth difference `q - p` at `(b, d1)`. -/
def QV2 (b d1 v : ℝ³) : Prop := QP2 ⟪v, b⟫ ⟪v, d1⟫

theorem T_lt_of_V2 {p q b d1 : ℝ³} (d2 : ℝ³) (h : QV2 b d1 (q - p)) :
    toLex (⟪p, b⟫, toLex (⟪p, d1⟫, ⟪p, d2⟫)) < toLex (⟪q, b⟫, toLex (⟪q, d1⟫, ⟪q, d2⟫)) := by
  rw [toLex_lt_iff]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩

theorem p2_tri {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : QP2 a b ∨ QP2 (-a) (-b) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inl (by linarith))
  · rcases h with h | h
    · exact absurd ha h
    rcases lt_or_gt_of_ne h with hb | hb
    · exact Or.inr (Or.inr ⟨by rw [ha]; ring, by linarith⟩)
    · exact Or.inl (Or.inr ⟨ha, hb⟩)
  · exact Or.inl (Or.inl ha)

theorem p2_zero3 {a1 b1 a2 b2 a3 b3 u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : QP2 a1 b1) (h2 : QP2 a2 b2) (h3 : QP2 a3 b3)
    (ha : u * a1 + v * a2 + w * a3 = 0) (hb : u * b1 + v * b2 + w * b3 = 0) : False := by
  have pa : ∀ {a b : ℝ}, QP2 a b → 0 ≤ a := fun h => by rcases h with h | ⟨h, _⟩ <;> linarith
  have pb : ∀ {a b : ℝ}, QP2 a b → a = 0 → 0 < b := fun h h0 => by
    rcases h with h | ⟨_, h⟩
    · linarith
    · exact h
  have m1 := mul_nonneg hu.le (pa h1)
  have m2 := mul_nonneg hv.le (pa h2)
  have m3 := mul_nonneg hw.le (pa h3)
  have e1 : a1 = 0 := (mul_eq_zero.mp (by linarith : u * a1 = 0)).resolve_left hu.ne'
  have e2 : a2 = 0 := (mul_eq_zero.mp (by linarith : v * a2 = 0)).resolve_left hv.ne'
  have e3 : a3 = 0 := (mul_eq_zero.mp (by linarith : w * a3 = 0)).resolve_left hw.ne'
  nlinarith [mul_pos hu (pb h1 e1), mul_pos hv (pb h2 e2), mul_pos hw (pb h3 e3)]

/-- Three `QV2` vectors with a positive combination `0`: impossible. -/
theorem v2_zero3 {b d1 p q r : ℝ³} {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : QV2 b d1 p) (h2 : QV2 b d1 q) (h3 : QV2 b d1 r) (h : u • p + v • q + w • r = 0) : False := by
  refine p2_zero3 hu hv hw h1 h2 h3 ?_ ?_
  · have := congrArg (fun y => ⟪y, b⟫) h
    simpa only [inner_add_left, inner_smul_left, conj_trivial, inner_zero_left] using this
  · have := congrArg (fun y => ⟪y, d1⟫) h
    simpa only [inner_add_left, inner_smul_left, conj_trivial, inner_zero_left] using this

/-- In-plane separation: `w = α M + β N`, `D = σ M` (`β, σ ≠ 0`) separate every nonzero `v ∈ span (M, N)`. -/
theorem sep {M N v : ℝ³} {α β σ p q : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (hv : v = p • M + q • N)
    (hv0 : v ≠ 0) : QV2 (α • M + β • N) (σ • M) v ∨ QV2 (α • M + β • N) (σ • M) (-v) := by
  unfold QV2
  rw [inner_neg_left, inner_neg_left]
  apply p2_tri
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [inner_smul_right] at h2
  have hM : ⟪v, M⟫ = 0 := (mul_eq_zero.mp h2).resolve_left hσ
  rw [inner_add_right, inner_smul_right, inner_smul_right, hM] at h1
  have hN : ⟪v, N⟫ = 0 := (mul_eq_zero.mp (by linarith : β * ⟪v, N⟫ = 0)).resolve_left hβ
  have h0 : ⟪v, p • M + q • N⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hM, hN]; ring
  rw [← hv] at h0
  exact hv0 (inner_self_eq_zero.mp h0)

/-! ### 3. The two rims -/

variable {x : Fin 7 → ℝ³}

/-- Rim A `2-5-3-4-6` (quad `0345` back). -/
def qrimA : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
/-- Rim B `2-5-0-4-6` (quad `0345` front). -/
def qrimB : ZMod 5 → Fin 7 := ![2, 5, 0, 4, 6]

theorem qrimA_inj : Function.Injective qrimA := by
  intro a b h; revert a b h; decide
theorem qrimB_inj : Function.Injective qrimB := by
  intro a b h; revert a b h; decide

theorem qrimA_cyc : S0xCycUD s0x_S24 qrimA {6, 7, 8} {2, 3, 4, 5} := by decide
theorem qrimB_cyc : S0xCycUD s0x_S24 qrimB {3, 6, 7, 8} {2, 4, 5} := by decide

/-- Depth triple of a point at the lex view `(b, d1, d2)`. -/
noncomputable def Tz (b d1 d2 p : ℝ³) : Lex (ℝ × Lex (ℝ × ℝ)) := toLex (⟪p, b⟫, toLex (⟪p, d1⟫, ⟪p, d2⟫))

theorem leafA (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (h2 : ⟪F.N 2, b⟫ < 0) (h4 : ⟪F.N 4, b⟫ < 0)
    (h5 : ⟪F.N 5, b⟫ < 0) (h6 : 0 < ⟪F.N 6, b⟫) (h7 : 0 < ⟪F.N 7, b⟫) (h8 : 0 < ⟪F.N 8, b⟫)
    (h3b : ⟪F.N 3, b⟫ = 0) (h3d1 : ⟪F.N 3, d1⟫ = 0) (h3d2 : ⟪F.N 3, d2⟫ < 0)
    (hR : RobUniO (fun i => Tz b d1 d2 (x (qrimA i)))) : Gen.LexAny F := by
  refine ⟨5, inferInstance, qrimA, {6, 7, 8}, {2, 3, 4, 5}, b, d1, d2, by norm_num, qrimA_inj, qrimA_cyc,
    ?_, ?_, (robUniLex_iff_O _).2 hR⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl h6
    · exact Or.inl h7
    · exact Or.inl h8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by rw [h3b, neg_zero], Or.inr ⟨by rw [h3d1, neg_zero], by linarith⟩⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

theorem leafB (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (h2 : ⟪F.N 2, b⟫ < 0) (h4 : ⟪F.N 4, b⟫ < 0)
    (h5 : ⟪F.N 5, b⟫ < 0) (h6 : 0 < ⟪F.N 6, b⟫) (h7 : 0 < ⟪F.N 7, b⟫) (h8 : 0 < ⟪F.N 8, b⟫)
    (h3b : ⟪F.N 3, b⟫ = 0) (h3d1 : ⟪F.N 3, d1⟫ = 0) (h3d2 : 0 < ⟪F.N 3, d2⟫)
    (hR : RobUniO (fun i => Tz b d1 d2 (x (qrimB i)))) : Gen.LexAny F := by
  refine ⟨5, inferInstance, qrimB, {3, 6, 7, 8}, {2, 4, 5}, b, d1, d2, by norm_num, qrimB_inj, qrimB_cyc,
    ?_, ?_, (robUniLex_iff_O _).2 hR⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨h3b, Or.inr ⟨h3d1, h3d2⟩⟩
    · exact Or.inl h6
    · exact Or.inl h7
    · exact Or.inl h8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-! ### 4. Assembly at a level point -/

/-- Metric-free facet facts on the pencil. -/
theorem pencil_facets (F : S0xFac 9 s0x_S24 x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ⟪F.N 2, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ < 0 ∧ ⟪F.N 4, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ < 0 ∧
    ⟪F.N 3, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ = 0 ∧ ⟪F.N 3, x 4 - x 0⟫ = 0 ∧
    0 < ⟪F.N 3, x 0 - x 1⟫ := by
  have a20 := up_of_mem F (t := 2) (i := 0) (j := 4) (by decide) (by decide)
  have a25 := zero_of_mem F (t := 2) (i := 5) (j := 0) (by decide) (by decide)
  have a40 := up_of_mem F (t := 4) (i := 0) (j := 5) (by decide) (by decide)
  have a44 := zero_of_mem F (t := 4) (i := 4) (j := 0) (by decide) (by decide)
  have a34 := zero_of_mem F (t := 3) (i := 4) (j := 0) (by decide) (by decide)
  have a35 := zero_of_mem F (t := 3) (i := 5) (j := 0) (by decide) (by decide)
  have a01 := up_of_mem F (t := 3) (i := 0) (j := 1) (by decide) (by decide)
  have n1 : ∀ (t : Fin 9) (i j : Fin 7), ⟪F.N t, x i - x j⟫ = -⟪F.N t, x j - x i⟫ := by
    intro t i j; rw [← inner_neg_right, neg_sub]
  simp only [inner_add_right, inner_smul_right]
  refine ⟨?_, ?_, ?_, a34, a01⟩
  · rw [n1, a25]; nlinarith [mul_pos hα a20]
  · rw [n1 4 5 0, a44]; nlinarith [mul_pos hβ a40]
  · rw [a34, a35]; ring

/-- Larger center (rules `H > 0, L > 0` / `H < 0, R' > 0`). -/
theorem lexAny_center (F : S0xFac 9 s0x_S24 x) {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : σ ≠ 0)
    (h5 : ⟪F.N 5, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ < 0)
    (h6 : 0 < ⟪F.N 6, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (hR : (QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 2 - x 6) ∧
            QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 5 - x 2)) ∨
          (QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 6 - x 2) ∧
            QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 4 - x 6)) ∨
          (QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 6 - x 2) ∧
            QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 2 - x 5)) ∨
          (QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 2 - x 6) ∧
            QV2 (α • (x 4 - x 0) + β • (x 5 - x 0)) (σ • (x 4 - x 0)) (x 6 - x 4))) :
    Gen.LexAny F := by
  set w := α • (x 4 - x 0) + β • (x 5 - x 0) with hw
  set D := σ • (x 4 - x 0) with hD
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have T := Minimality.T24.M4.type24OfFac F
  have ne : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 := fun i j h => sub_ne_zero.mpr (T.inj.ne h)
  obtain ⟨n2, n4, n3w, n3M, n3d⟩ := pencil_facets F hα hβ
  have n3D : ⟪F.N 3, D⟫ = 0 := by rw [hD, inner_smul_right, n3M, mul_zero]
  have n3u : ⟪F.N 3, x 1 - x 0⟫ < 0 := by
    rw [← neg_sub, inner_neg_right]; linarith
  -- quad pairs
  have tri : ∀ i j : Fin 7, i ≠ j → (∃ p q : ℝ, x i - x j = p • (x 4 - x 0) + q • (x 5 - x 0)) →
      QV2 w D (x i - x j) ∨ QV2 w D (x j - x i) := by
    intro i j hij ⟨p, q, hpq⟩
    rcases sep (α := α) hβ.ne' hσ hpq (ne i j hij) with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_sub] at h)
  have t30 := tri 3 0 (by decide) ⟨s, t, hdec⟩
  have t34 := tri 3 4 (by decide) ⟨s - 1, t, by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module⟩
  have t35 := tri 3 5 (by decide) ⟨s, t - 1, by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module⟩
  have t40 := tri 4 0 (by decide) ⟨1, 0, by module⟩
  have t50 := tri 5 0 (by decide) ⟨0, 1, by module⟩
  have hst1 : 0 < s + t - 1 := by linarith
  -- center facts
  have c3hi : QV2 w D (x 3 - x 0) → QV2 w D (x 3 - x 4) ∨ QV2 w D (x 3 - x 5) := by
    intro h30
    by_contra hc; push Not at hc
    have h43 := t34.resolve_left hc.1
    have h53 := t35.resolve_left hc.2
    exact v2_zero3 hs ht hst1 h43 h53 h30 (by
      rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel,
        show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module)
  have c0hi : QV2 w D (x 0 - x 3) → QV2 w D (x 0 - x 4) ∨ QV2 w D (x 0 - x 5) := by
    intro h03
    by_contra hc; push Not at hc
    have h40 := t40.resolve_right hc.1
    have h50 := t50.resolve_right hc.2
    exact v2_zero3 hs ht one_pos h40 h50 h03 (by
      rw [show x 0 - x 3 = -(x 3 - x 0) by abel, hdec]; module)
  have c0lo : QV2 w D (x 3 - x 0) → QV2 w D (x 4 - x 0) ∨ QV2 w D (x 5 - x 0) := by
    intro h30
    by_contra hc; push Not at hc
    have h04 := t40.resolve_left hc.1
    have h05 := t50.resolve_left hc.2
    exact v2_zero3 hs ht one_pos h04 h05 h30 (by
      rw [hdec]; module)
  have c3lo : QV2 w D (x 0 - x 3) → QV2 w D (x 4 - x 3) ∨ QV2 w D (x 5 - x 3) := by
    intro h03
    by_contra hc; push Not at hc
    have h34 := t34.resolve_right hc.1
    have h35 := t35.resolve_right hc.2
    exact v2_zero3 hs ht hst1 h34 h35 h03 (by
      rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel,
        show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel,
        show x 0 - x 3 = -(x 3 - x 0) by abel, hdec]; module)
  rcases hR with hR | hR | hR | hR
  -- larger center
  · rcases t30 with h30 | h03
    · refine leafA F w D (x 1 - x 0) n2 n4 h5 h6 h7 h8 n3w n3D n3u ?_
      refine rob_larger ?_ (Or.inl ⟨T_lt_of_V2 _ hR.1, T_lt_of_V2 _ hR.2⟩)
      rcases c3hi h30 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
    · refine leafB F w D (x 0 - x 1) n2 n4 h5 h6 h7 h8 n3w n3D n3d ?_
      refine rob_larger ?_ (Or.inl ⟨T_lt_of_V2 _ hR.1, T_lt_of_V2 _ hR.2⟩)
      rcases c0hi h03 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
  · rcases t30 with h30 | h03
    · refine leafA F w D (x 1 - x 0) n2 n4 h5 h6 h7 h8 n3w n3D n3u ?_
      refine rob_larger ?_ (Or.inr ⟨T_lt_of_V2 _ hR.1, T_lt_of_V2 _ hR.2⟩)
      rcases c3hi h30 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
    · refine leafB F w D (x 0 - x 1) n2 n4 h5 h6 h7 h8 n3w n3D n3d ?_
      refine rob_larger ?_ (Or.inr ⟨T_lt_of_V2 _ hR.1, T_lt_of_V2 _ hR.2⟩)
      rcases c0hi h03 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
  -- smaller center
  · rcases t30 with h30 | h03
    · refine leafB F w D (x 0 - x 1) n2 n4 h5 h6 h7 h8 n3w n3D n3d ?_
      refine rob_smaller ?_ (Or.inl ⟨T_lt_of_V2 _ hR.2, T_lt_of_V2 _ hR.1⟩)
      rcases c0lo h30 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
    · refine leafA F w D (x 1 - x 0) n2 n4 h5 h6 h7 h8 n3w n3D n3u ?_
      refine rob_smaller ?_ (Or.inl ⟨T_lt_of_V2 _ hR.2, T_lt_of_V2 _ hR.1⟩)
      rcases c3lo h03 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
  · rcases t30 with h30 | h03
    · refine leafB F w D (x 0 - x 1) n2 n4 h5 h6 h7 h8 n3w n3D n3d ?_
      refine rob_smaller ?_ (Or.inr ⟨T_lt_of_V2 _ hR.2, T_lt_of_V2 _ hR.1⟩)
      rcases c0lo h30 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)
    · refine leafA F w D (x 1 - x 0) n2 n4 h5 h6 h7 h8 n3w n3D n3u ?_
      refine rob_smaller ?_ (Or.inr ⟨T_lt_of_V2 _ hR.2, T_lt_of_V2 _ hR.1⟩)
      rcases c3lo h03 with h | h
      · exact Or.inl (T_lt_of_V2 _ h)
      · exact Or.inr (T_lt_of_V2 _ h)

/-- **Level test** (Astra A5 3a, sharper version).  On the pencil `w = α M + β N` (`α, β > 0`) with the five
strict facet signs `126` down, `235, 236, 346` up, a level point `H(w) = 0` with `H(M) ≠ 0` and
`L(w) ≠ 0 ∨ R'(w) ≠ 0` is a `Gen.LexAny` leaf. -/
theorem quadLevel_lexAny (F : S0xFac 9 s0x_S24 x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h5 : ⟪F.N 5, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ < 0)
    (h6 : 0 < ⟪F.N 6, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, α • (x 4 - x 0) + β • (x 5 - x 0)⟫)
    (hH : ⟪x 2 - x 6, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ = 0) (hHM : ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0)
    (hgap : ⟪x 5 - x 2, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ ≠ 0 ∨
      ⟪x 4 - x 6, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ ≠ 0) : Gen.LexAny F := by
  set w := α • (x 4 - x 0) + β • (x 5 - x 0) with hw
  set h := ⟪x 2 - x 6, x 4 - x 0⟫ with hh
  have hh2 : 0 < h * h := mul_self_pos.mpr hHM
  have flip : ∀ i j : Fin 7, ⟪x i - x j, w⟫ = -⟪x j - x i, w⟫ := by
    intro i j; rw [← inner_neg_left, neg_sub]
  -- H > 0 with D = h M, H < 0 with D = -h M
  have Hp : QV2 w (h • (x 4 - x 0)) (x 2 - x 6) := Or.inr ⟨hH, by rw [inner_smul_right]; exact hh2⟩
  have Hn : QV2 w ((-h) • (x 4 - x 0)) (x 6 - x 2) := Or.inr ⟨by rw [flip, hH, neg_zero], by
    rw [inner_smul_right, ← neg_sub, inner_neg_left, ← hh]; nlinarith⟩
  have hn : -h ≠ 0 := neg_ne_zero.mpr hHM
  rcases lt_trichotomy ⟪x 5 - x 2, w⟫ 0 with hl | hl | hl
  · exact lexAny_center F hα hβ hn h5 h6 h7 h8
      (Or.inr (Or.inr (Or.inl ⟨Hn, Or.inl (by rw [flip]; linarith)⟩)))
  · have hr : ⟪x 4 - x 6, w⟫ ≠ 0 := hgap.resolve_left (by rw [hl]; exact fun h => h rfl)
    rcases lt_or_gt_of_ne hr with hr | hr
    · exact lexAny_center F hα hβ hHM h5 h6 h7 h8
        (Or.inr (Or.inr (Or.inr ⟨Hp, Or.inl (by rw [flip]; linarith)⟩)))
    · exact lexAny_center F hα hβ hn h5 h6 h7 h8 (Or.inr (Or.inl ⟨Hn, Or.inl hr⟩))
  · exact lexAny_center F hα hβ hHM h5 h6 h7 h8 (Or.inl ⟨Hp, Or.inl hl⟩)

/-! ### 5. The `a, d > 1` corner (frame form) -/

/-- Facet values along the quad decomposition (frame facts). -/
theorem fdec (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t) (u : Fin 9) :
    F.f u (x 3) - F.f u (x 0) = s * (F.f u (x 4) - F.f u (x 0)) + t * (F.f u (x 5) - F.f u (x 0)) := by
  have e3 := fac_eval_Yf F u 3
  have e4 := fac_eval_Yf F u 4
  have e5 := fac_eval_Yf F u 5
  have c0 := congrFun H.hx3 0
  have c1 := congrFun H.hx3 1
  have c2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at c0 c1 c2
  have y00 : Yf x 0 0 = 1 := by rw [H.hY0]; rfl
  have y01 : Yf x 0 1 = 0 := by rw [H.hY0]; rfl
  have y02 : Yf x 0 2 = 0 := by rw [H.hY0]; rfl
  linear_combination e3 - s * e4 - t * e5 + (F.f u (x 0) - F.f u (x 1)) * c0 +
    (F.f u (x 2) - F.f u (x 1)) * c1 + (F.f u (x 6) - F.f u (x 1)) * c2 +
    (1 - s - t) * (F.f u (x 0) - F.f u (x 1)) * y00 + (1 - s - t) * (F.f u (x 2) - F.f u (x 1)) * y01 +
    (1 - s - t) * (F.f u (x 6) - F.f u (x 1)) * y02

/-- On the corner `a, d > 1`, `s, t ≤ 1`, guard (16): the strict facet signs `126` down, `235, 236, 346` up on the
whole open pencil `α, β > 0`. -/
theorem corner_facets (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (ha : 1 < Yf x 4 0) (hd : 1 < Yf x 5 0) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (h16 : omega3 x * (Yf x 4 0 - 1) < Yf x 4 1 + Yf x 4 2 ∧
      omega3 x * (Yf x 5 0 - 1) < Yf x 5 1 + Yf x 5 2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ⟪F.N 5, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ < 0 ∧ 0 < ⟪F.N 6, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ ∧
    0 < ⟪F.N 7, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ ∧ 0 < ⟪F.N 8, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ := by
  have iw : ∀ u : Fin 9, ⟪F.N u, α • (x 4 - x 0) + β • (x 5 - x 0)⟫ =
      α * (F.f u (x 4) - F.f u (x 0)) + β * (F.f u (x 5) - F.f u (x 0)) := by
    intro u; rw [inner_add_right, inner_smul_right, inner_smul_right, F.inner_sub, F.inner_sub]
  rw [iw, iw, iw, iw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e4 := fac_eval_Yf F 5 4
    have e5 := fac_eval_Yf F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4 e5
    have k := F.neg 5 0 (by decide)
    have key : α * (F.f 5 (x 4) - F.f 5 (x 0)) + β * (F.f 5 (x 5) - F.f 5 (x 0)) =
        (α * (Yf x 4 0 - 1) + β * (Yf x 5 0 - 1)) * F.f 5 (x 0) := by
      linear_combination α * e4 + β * e5
    rw [key]
    exact mul_neg_of_pos_of_neg (by nlinarith [mul_pos hα (sub_pos.2 ha), mul_pos hβ (sub_pos.2 hd)]) k
  · have h6d := fdec F H 6
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at h6d
    have k := F.neg 6 0 (by decide)
    have hs := H.hs
    have key : s * (α * (F.f 6 (x 4) - F.f 6 (x 0)) + β * (0 - F.f 6 (x 0))) =
        (α * (1 - t) + s * β) * (-F.f 6 (x 0)) := by
      linear_combination (-α) * h6d
    rw [F.zero 6 5 (by decide)]
    have hp : 0 < (α * (1 - t) + s * β) * (-F.f 6 (x 0)) :=
      mul_pos (by nlinarith [mul_nonneg hα.le (sub_nonneg.2 ht1), mul_pos hs hβ]) (by linarith)
    rw [← key] at hp
    exact pos_of_mul_pos_right hp hs.le
  · have hE := frameE_det_ne_of_fac F
    have e30 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
    have e31 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
    have e32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
    have hp := H.p30
    have hw3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
      rw [e30, e31, e32]; rw [e30] at hp; unfold omega3; field_simp
    have e3 := fac_eval_Yf F 7 3
    have e4 := fac_eval_Yf F 7 4
    have e5 := fac_eval_Yf F 7 5
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3 e4 e5
    rw [F.zero 7 3 (by decide)] at e3
    have k := F.neg 7 1 (by decide)
    have hg0 : Yf x 3 0 * ((F.f 7 (x 0) - F.f 7 (x 1)) + omega3 x * (-F.f 7 (x 1))) = 0 := by
      linear_combination -e3 + (-F.f 7 (x 1)) * hw3
    have hg := (mul_eq_zero.mp hg0).resolve_left hp.ne'
    have key : α * (F.f 7 (x 4) - F.f 7 (x 0)) + β * (F.f 7 (x 5) - F.f 7 (x 0)) =
        α * ((-F.f 7 (x 1)) * (Yf x 4 1 + Yf x 4 2 - omega3 x * (Yf x 4 0 - 1))) +
        β * ((-F.f 7 (x 1)) * (Yf x 5 1 + Yf x 5 2 - omega3 x * (Yf x 5 0 - 1))) := by
      linear_combination α * e4 + β * e5 + (α * (Yf x 4 0 - 1) + β * (Yf x 5 0 - 1)) * hg
    rw [key]
    have k' : 0 < -F.f 7 (x 1) := by linarith
    have := mul_pos hα (mul_pos k' (by linarith [h16.1] : 0 < Yf x 4 1 + Yf x 4 2 - omega3 x * (Yf x 4 0 - 1)))
    have := mul_pos hβ (mul_pos k' (by linarith [h16.2] : 0 < Yf x 5 1 + Yf x 5 2 - omega3 x * (Yf x 5 0 - 1)))
    linarith
  · have h8d := fdec F H 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at h8d
    have k := F.neg 8 0 (by decide)
    have ht := H.ht
    have key : t * (α * (0 - F.f 8 (x 0)) + β * (F.f 8 (x 5) - F.f 8 (x 0))) =
        (t * α + (1 - s) * β) * (-F.f 8 (x 0)) := by
      linear_combination (-β) * h8d
    rw [F.zero 8 4 (by decide)]
    have hp : 0 < (t * α + (1 - s) * β) * (-F.f 8 (x 0)) :=
      mul_pos (by nlinarith [mul_nonneg hβ.le (sub_nonneg.2 hs1), mul_pos ht hα]) (by linarith)
    rw [← key] at hp
    exact pos_of_mul_pos_right hp ht.le

/-- **Quad sweep on the `a, d > 1` corner** (Astra A5 3a/3b, branch #7).  Sign change `H(M) < 0 < H(N)` of
`H = z2 - z6` on the pencil, level point `w* = H(N) M - H(M) N`, and the gap test `L(w*) ≠ 0 ∨ R'(w*) ≠ 0`.
(`OB1`, `CbarIn` of the referee's statement are not needed.) -/
theorem quadSweep_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (ha : 1 < Yf x 4 0) (hd : 1 < Yf x 5 0) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (h16 : omega3 x * (Yf x 4 0 - 1) < Yf x 4 1 + Yf x 4 2 ∧
      omega3 x * (Yf x 5 0 - 1) < Yf x 5 1 + Yf x 5 2)
    (hHM : ⟪x 2 - x 6, x 4 - x 0⟫ < 0) (hHN : 0 < ⟪x 2 - x 6, x 5 - x 0⟫)
    (hgap : ⟪x 5 - x 2, ⟪x 2 - x 6, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 2 - x 6, x 4 - x 0⟫ • (x 5 - x 0)⟫ ≠ 0 ∨
      ⟪x 4 - x 6, ⟪x 2 - x 6, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 2 - x 6, x 4 - x 0⟫ • (x 5 - x 0)⟫ ≠ 0) :
    Gen.LexAny F := by
  have hw : ⟪x 2 - x 6, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 2 - x 6, x 4 - x 0⟫ • (x 5 - x 0) =
      ⟪x 2 - x 6, x 5 - x 0⟫ • (x 4 - x 0) + (-⟪x 2 - x 6, x 4 - x 0⟫) • (x 5 - x 0) := by
    rw [neg_smul, ← sub_eq_add_neg]
  rw [hw] at hgap
  have hβ : 0 < -⟪x 2 - x 6, x 4 - x 0⟫ := neg_pos.mpr hHM
  obtain ⟨h5, h6, h7, h8⟩ := corner_facets F H ha hd hs1 ht1 h16 hHN hβ
  refine quadLevel_lexAny F hHN hβ h5 h6 h7 h8 ?_ hHM.ne hgap
  rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

/-! ### 6. Companion: the endpoint sign `H(M) < 0` from the left box row, the mirror of (10) and hole row 5
(Astra A5 3b, guard (17)), and the mirror `H(N) > 0`.  Gram notation at `x1`: `g = |e0|²`, `X = |e2|²`,
`Y = |e6|²`, `i = -⟪e0, e2⟫`, `j = -⟪e0, e6⟫`, `k = -⟪e2, e6⟫` (`e_v = x v - x 1`). -/

/-- Pure core.  `H = b X - c Y + α (j - i) + (b - c) k` (`= ⟪x2 - x6, x4 - x0⟫`, `α = a - 1`, `C = c + α`),
`U = g + j`, `W = Y + j`, `I = i - k`; `l4 + h4 = o`, `C l4 = b h4 + b`. -/
theorem hM_neg_core {g X Y i j k α b c β e f o l4 h4 : ℝ}
    (hlh : l4 + h4 = o) (hCl : (c + α) * l4 = b * h4 + b) (hl4 : 0 ≤ l4) (hh4 : 0 ≤ h4)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ c + α) (hβ : 0 ≤ β) (hf : 0 ≤ f)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hW : 0 < Y + j)
    (hbox : b * X ≤ (c + α) * g + (c + α - b) * i)
    (h10m : g + j ≤ h4 * (Y + j) + l4 * (i - k))
    (h5 : e * (i - k) ≤ β * (g + j) + f * o * (Y + j) - (β + f) * (1 + o) * j - e * (1 + o) * k)
    (he : β * l4 < e) (h17 : ((c + α) * e + f * o * b) * h4 < c * (e - o * (β + f))) :
    b * X - c * Y + α * (j - i) + (b - c) * k < 0 := by
  have hE : 0 < e - β * l4 := by linarith
  have he0 : 0 ≤ e := by nlinarith [mul_nonneg hβ hl4]
  have hcb : 0 ≤ c + b * h4 := by nlinarith [mul_nonneg hb hh4]
  have s1 : 0 ≤ (c + α) * g + (c + α - b) * i - b * X := by linarith
  have s2 : 0 ≤ h4 * (Y + j) + l4 * (i - k) - (g + j) := by linarith
  have s3 : 0 ≤ β * (g + j) + f * o * (Y + j) - (β + f) * (1 + o) * j - e * (1 + o) * k - e * (i - k) := by
    linarith
  have ho1 : (0 : ℝ) ≤ 1 + o := by linarith
  have key : (e - β * l4) * (b * X - c * Y + α * (j - i) + (b - c) * k) =
      ((((c + α) * e + f * o * b) * h4 - c * (e - o * (β + f))) - b * β * h4) * (Y + j) -
      ((e - β * l4) * ((c + α) * g + (c + α - b) * i - b * X) +
        (e - β * l4) * (c + α) * (h4 * (Y + j) + l4 * (i - k) - (g + j)) +
        (c + b * h4) * (β * (g + j) + f * o * (Y + j) - (β + f) * (1 + o) * j - e * (1 + o) * k -
          e * (i - k)) +
        (c + b * h4) * β * (h4 * (Y + j) + l4 * (i - k) - (g + j)) +
        (c + b * h4) * (β + f) * (1 + o) * j + (c + b * h4) * e * (1 + o) * k) := by
    linear_combination ((e - β * l4) * (i - k) - β * h4 * (Y + j)) * hCl + (c * β * (Y + j)) * hlh
  have p1 := mul_nonneg hE.le s1
  have p2 := mul_nonneg (mul_nonneg hE.le hC) s2
  have p3 := mul_nonneg hcb s3
  have p4 := mul_nonneg (mul_nonneg hcb hβ) s2
  have p5 := mul_nonneg (mul_nonneg (mul_nonneg hcb (add_nonneg hβ hf)) ho1) hj
  have p6 := mul_nonneg (mul_nonneg (mul_nonneg hcb he0) ho1) hk
  have p7 := mul_nonneg (mul_nonneg (mul_nonneg hb hβ) hh4) hW.le
  have p8 := mul_neg_of_neg_of_pos (sub_neg.mpr h17) hW
  by_contra hn; push Not at hn
  have p9 := mul_nonneg hE.le hn
  linarith

/-- **`H(M) < 0` (wired, Gram form).**  `x4 = x1 + a e0 + b e2 + c e6`; rows: left box row, mirror of (10)
(`z0 ≤ z6` at `e0 + l4 e2 + (o - l4) e6`, `(a + c - 1 + b) l4 = b (1 + o)`), hole row 5 (`z0 ≤ z5` at
`e0 + o e6`); OB1 (`j, k ≥ 0`); guard (17). -/
theorem hHM_of_rows {x : Fin 7 → ℝ³} {a b c d e f o l4 g X Y i j k : ℝ}
    (hx4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (hx5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hg : ⟪x 0 - x 1, x 0 - x 1⟫ = g) (hX : ⟪x 2 - x 1, x 2 - x 1⟫ = X) (hY : ⟪x 6 - x 1, x 6 - x 1⟫ = Y)
    (hi : ⟪x 0 - x 1, x 2 - x 1⟫ = -i) (hj : ⟪x 0 - x 1, x 6 - x 1⟫ = -j) (hk : ⟪x 2 - x 1, x 6 - x 1⟫ = -k)
    (hl : (a + c - 1 + b) * l4 = b * (1 + o)) (hl4 : 0 ≤ l4) (hh4 : l4 ≤ o)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hj0 : 0 ≤ j) (hk0 : 0 ≤ k) (hW : 0 < Y + j)
    (hbox : b * X ≤ (a + c - 1) * g + (a + c - 1 - b) * i)
    (h10m : ⟪x 0 - x 1, (x 0 - x 1) + l4 • (x 2 - x 1) + (o - l4) • (x 6 - x 1)⟫ ≤
      ⟪x 6 - x 1, (x 0 - x 1) + l4 • (x 2 - x 1) + (o - l4) • (x 6 - x 1)⟫)
    (h5 : ⟪x 0 - x 1, (x 0 - x 1) + o • (x 6 - x 1)⟫ ≤ ⟪x 5 - x 1, (x 0 - x 1) + o • (x 6 - x 1)⟫)
    (he : (d - 1) * l4 < e)
    (h17 : ((a + c - 1) * e + f * o * b) * (o - l4) < c * (e - o * (d - 1 + f))) :
    ⟪x 2 - x 6, x 4 - x 0⟫ < 0 := by
  have hj' : ⟪x 6 - x 1, x 0 - x 1⟫ = -j := by rw [real_inner_comm]; exact hj
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ = -i := by rw [real_inner_comm]; exact hi
  have hk' : ⟪x 6 - x 1, x 2 - x 1⟫ = -k := by rw [real_inner_comm]; exact hk
  rw [hx5] at h5
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    hg, hY, hi, hj, hk, hi', hj', hk'] at h10m h5
  have eH : ⟪x 2 - x 6, x 4 - x 0⟫ = b * X - c * Y + (a - 1) * (j - i) + (b - c) * k := by
    have v4 : x 4 - x 0 = (a - 1) • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) := by
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hx4]; module
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, v4]
    set e0 := x 0 - x 1
    set e2 := x 2 - x 1
    set e6 := x 6 - x 1
    simp only [inner_add_right, inner_sub_left, inner_smul_right, hX, hY, hk, hi', hj', hk']
    ring
  rw [eH]
  refine hM_neg_core (l4 := l4) (h4 := o - l4) (β := d - 1) (e := e) (f := f) (o := o) (g := g)
    (by ring) (by linear_combination hl) hl4 (by linarith) hb hc (by linarith) (by linarith) hf
    hj0 hk0 hW (by linarith) (by linarith) (by linarith) he (by linarith)

/-- **`H(N) > 0`**, the mirror (`a ↔ d`, `b ↔ f`, `c ↔ e`, `X ↔ Y`, `i ↔ j`): right box row, (10) itself
(`z0 ≤ z2` at `e0 + (o - l) e2 + l e6`, `(d + e - 1 + f) l = f (1 + o)`), hole row `z0 ≤ z4` at `e0 + o e2`. -/
theorem hHN_of_rows {x : Fin 7 → ℝ³} {a b c d e f o l g X Y i j k : ℝ}
    (hx4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (hx5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hg : ⟪x 0 - x 1, x 0 - x 1⟫ = g) (hX : ⟪x 2 - x 1, x 2 - x 1⟫ = X) (hY : ⟪x 6 - x 1, x 6 - x 1⟫ = Y)
    (hi : ⟪x 0 - x 1, x 2 - x 1⟫ = -i) (hj : ⟪x 0 - x 1, x 6 - x 1⟫ = -j) (hk : ⟪x 2 - x 1, x 6 - x 1⟫ = -k)
    (hl : (d + e - 1 + f) * l = f * (1 + o)) (hl0 : 0 ≤ l) (hh : l ≤ o)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hf : 0 ≤ f) (he0 : 0 ≤ e) (hb : 0 ≤ b)
    (hi0 : 0 ≤ i) (hk0 : 0 ≤ k) (hW : 0 < X + i)
    (hbox : f * Y ≤ (d + e - 1) * g + (d + e - 1 - f) * j)
    (h10 : ⟪x 0 - x 1, (x 0 - x 1) + (o - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ≤
      ⟪x 2 - x 1, (x 0 - x 1) + (o - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫)
    (h4 : ⟪x 0 - x 1, (x 0 - x 1) + o • (x 2 - x 1)⟫ ≤ ⟪x 4 - x 1, (x 0 - x 1) + o • (x 2 - x 1)⟫)
    (hc : (a - 1) * l < c)
    (h17 : ((d + e - 1) * c + b * o * f) * (o - l) < e * (c - o * (a - 1 + b))) :
    0 < ⟪x 2 - x 6, x 5 - x 0⟫ := by
  have hj' : ⟪x 6 - x 1, x 0 - x 1⟫ = -j := by rw [real_inner_comm]; exact hj
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ = -i := by rw [real_inner_comm]; exact hi
  have hk' : ⟪x 6 - x 1, x 2 - x 1⟫ = -k := by rw [real_inner_comm]; exact hk
  rw [hx4] at h4
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    hg, hX, hi, hj, hk, hi', hj', hk'] at h10 h4
  have eH : ⟪x 2 - x 6, x 5 - x 0⟫ = -(f * Y - e * X + (d - 1) * (i - j) + (f - e) * k) := by
    have v5 : x 5 - x 0 = (d - 1) • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1) := by
      rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hx5]; module
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, v5]
    set e0 := x 0 - x 1
    set e2 := x 2 - x 1
    set e6 := x 6 - x 1
    simp only [inner_add_right, inner_sub_left, inner_smul_right, hX, hY, hk, hi', hj', hk']
    ring
  rw [eH, neg_pos]
  refine hM_neg_core (X := Y) (Y := X) (i := j) (j := i) (k := k) (l4 := l) (h4 := o - l) (β := a - 1)
    (e := c) (f := b) (o := o) (g := g) (b := f) (c := e) (α := d - 1)
    (by ring) (by linear_combination hl) hl0 (by linarith) hf he0 (by linarith) (by linarith) hb
    hi0 hk0 hW (by linarith) (by linarith) (by linarith) hc (by linarith)

end Minimality.QSweep
