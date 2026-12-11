module

public import Minimality.LexCell
public import Minimality.EdgeViewLink

@[expose] public section

/-!
# s185: tail cells A / C on the edge-on tie `⟪x0 - x6, x5 - x3⟫ = 0` (scratch, not in the tree)

Lex view `(u, x5 - x6, 0)`, `u = x5 - x3`: the edge-on facets D (= 3) and G (= 6) are tilted up
(`5 ∈ D ∩ G`, `6 ∉ D ∪ G`).  Rims: cell A `![2,6,4,3]`, cell C `![1,2,3,4,6]`.
First key only: projected along `h = x0 - x6` (the tie direction) the rim points are in convex
position, so every alternating quadruple has a crossing relation of its diagonals modulo `h`;
on the tie `⟪h, u⟫ = 0` a weak double peak forces four equal depths, and a span relation of
`u` modulo `h` then gives `⟪u, u⟫ = 0`.
-/

set_option autoImplicit false

namespace Minimality.TailTieEO

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.LexCell Minimality.T24.SAT

/-- No weak double peak on a crossing quadruple (`a, c` one diagonal, `b, d` the other). -/
theorem ndp_of_cross {za zb zc zd wa wb wc wd : ℝ} (ha : 0 < wa) (hb : 0 < wb) (hc : 0 < wc)
    (hd : 0 < wd) (hw : wa + wc = wb + wd) (hx : wa * za + wc * zc = wb * zb + wd * zd)
    (hne : ¬ (za = zb ∧ zc = zb ∧ zd = zb)) :
    (za < zb ∨ zc < zb ∨ za < zd ∨ zc < zd) ∧ (zb < za ∨ zd < za ∨ zb < zc ∨ zd < zc) := by
  constructor
  · by_contra h
    push Not at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 := mul_nonneg (mul_pos hb ha).le (sub_nonneg.mpr h1)
    have e2 := mul_nonneg (mul_pos hb hc).le (sub_nonneg.mpr h2)
    have e3 := mul_nonneg (mul_pos hd ha).le (sub_nonneg.mpr h3)
    have e4 := mul_nonneg (mul_pos hd hc).le (sub_nonneg.mpr h4)
    have hQ : wb * wa * (za - zb) + wb * wc * (zc - zb) + wd * wa * (za - zd) +
        wd * wc * (zc - zd) = 0 := by
      linear_combination (wa + wc) * hx - (wa * za + wc * zc) * hw
    have q1 : wb * wa * (za - zb) = 0 := by linarith
    have q2 : wb * wc * (zc - zb) = 0 := by linarith
    have q3 : wd * wa * (za - zd) = 0 := by linarith
    have r1 : za = zb := by
      have := (mul_eq_zero.mp q1).resolve_left (mul_pos hb ha).ne'; linarith
    have r2 : zc = zb := by
      have := (mul_eq_zero.mp q2).resolve_left (mul_pos hb hc).ne'; linarith
    have r3 : za = zd := by
      have := (mul_eq_zero.mp q3).resolve_left (mul_pos hd ha).ne'; linarith
    exact hne ⟨r1, r2, by linarith⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 := mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr h1)
    have e2 := mul_nonneg (mul_pos ha hd).le (sub_nonneg.mpr h2)
    have e3 := mul_nonneg (mul_pos hc hb).le (sub_nonneg.mpr h3)
    have e4 := mul_nonneg (mul_pos hc hd).le (sub_nonneg.mpr h4)
    have hQ : wa * wb * (zb - za) + wa * wd * (zd - za) + wc * wb * (zb - zc) +
        wc * wd * (zd - zc) = 0 := by
      linear_combination (wb * zb + wd * zd) * hw - (wb + wd) * hx
    have q1 : wa * wb * (zb - za) = 0 := by linarith
    have q2 : wa * wd * (zd - za) = 0 := by linarith
    have q3 : wc * wb * (zb - zc) = 0 := by linarith
    have r1 : za = zb := by
      have := (mul_eq_zero.mp q1).resolve_left (mul_pos ha hb).ne'; linarith
    have r2 : za = zd := by
      have := (mul_eq_zero.mp q2).resolve_left (mul_pos ha hd).ne'; linarith
    have r3 : zc = zb := by
      have := (mul_eq_zero.mp q3).resolve_left (mul_pos hc hb).ne'; linarith
    exact hne ⟨r1, r3, by linarith⟩

/-- A relation modulo the tie direction `x0 - x6` holds for the depths at a tie view `u`. -/
theorem depth_cross {x : Fin 7 → ℝ³} {u : ℝ³} (hT : ⟪x 0 - x 6, u⟫ = 0) {a b c d : Fin 7}
    {wa wb wc wd κ : ℝ}
    (h : wa • x a + wc • x c = wb • x b + wd • x d + κ • (x 0 - x 6)) :
    wa * ⟪x a, u⟫ + wc * ⟪x c, u⟫ = wb * ⟪x b, u⟫ + wd * ⟪x d, u⟫ := by
  have := congrArg (fun v => ⟪v, u⟫) h
  simp only [inner_add_left, real_inner_smul_left, hT, mul_zero, add_zero] at this
  exact this

/-- A span relation of `u = x5 - x3` modulo the tie direction excludes equal depths of `a, b, c`. -/
theorem not_eq3_of_span {x : Fin 7 → ℝ³} (hx : Function.Injective x)
    (hT : ⟪x 0 - x 6, x 5 - x 3⟫ = 0) {a b c : Fin 7} {α β κ : ℝ}
    (h : x 5 - x 3 = α • (x b - x a) + β • (x c - x a) + κ • (x 0 - x 6)) :
    ¬ (⟪x b, x 5 - x 3⟫ = ⟪x a, x 5 - x 3⟫ ∧ ⟪x c, x 5 - x 3⟫ = ⟪x a, x 5 - x 3⟫) := by
  rintro ⟨h1, h2⟩
  have hne : x 5 - x 3 ≠ 0 := sub_ne_zero.mpr (fun e => absurd (hx e) (by decide))
  have hpos : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := real_inner_self_pos.mpr hne
  have := congrArg (fun v => ⟪v, x 5 - x 3⟫) h
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hT, mul_zero, add_zero,
    h1, h2, sub_self] at this
  rw [← inner_sub_left] at this
  linarith

/-- Lex facet signs shared by both cells: the view `(x5 - x3, x5 - x6, 0)` puts the edge-on
facets D (3) and G (6) up. -/
theorem lexPos_D {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    LexPos3 ⟪F.N 3, x 5 - x 3⟫ ⟪F.N 3, x 5 - x 6⟫ ⟪F.N 3, (0 : ℝ³)⟫ := by
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide), sub_self]
  · rw [F.inner_sub, F.zero 3 5 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 3 6 (by decide))

theorem lexPos_G {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    LexPos3 ⟪F.N 6, x 5 - x 3⟫ ⟪F.N 6, x 5 - x 6⟫ ⟪F.N 6, (0 : ℝ³)⟫ := by
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 3 (by decide), sub_self]
  · rw [F.inner_sub, F.zero 6 5 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 6 6 (by decide))

/-! ## Cell A: rim `![2,6,4,3]` -/

def cA185 : ZMod 4 → Fin 7 := ![2, 6, 4, 3]

theorem inj_cA185 : Function.Injective cA185 := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [cA185]

/-- **s185, cell A on the tie.**  Facet signs at `u = x5 - x3` of tail cell A (`pp35 = 66426`),
the tie `⟪x0 - x6, u⟫ = 0`, the crossing of the diagonals `2-4`, `6-3` modulo `x0 - x6`
and a span relation of `u` modulo `x0 - x6` give `IsRupert`. -/
theorem isRupert_tailA_tie {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : 0 < ⟪F.N 5, x 5 - x 3⟫) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hT : ⟪x 0 - x 6, x 5 - x 3⟫ = 0)
    (hX : ∃ w2 w4 w6 w3 κ : ℝ, 0 < w2 ∧ 0 < w4 ∧ 0 < w6 ∧ 0 < w3 ∧ w2 + w4 = w6 + w3 ∧
      w2 • x 2 + w4 • x 4 = w6 • x 6 + w3 • x 3 + κ • (x 0 - x 6))
    (hS : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 4 - x 3) + β • (x 6 - x 3) + κ • (x 0 - x 6)) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨w2, w4, w6, w3, κ, h2, h4, h6, h3, hw, hrel⟩ := hX
  obtain ⟨α, β, κ', hspan⟩ := hS
  have hd := depth_cross hT hrel
  have hne3 := not_eq3_of_span hx hT hspan
  obtain ⟨n1, n2⟩ := ndp_of_cross h2 h6 h4 h3 hw hd (by
    rintro ⟨e1, e2, e3⟩; exact hne3 ⟨by rw [e2, ← e3], by rw [← e3]⟩)
  let U0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
  let Dn0 : Finset (Fin 9) := {7, 8}
  have hcyc : S0xCycUD s0x_S24 cA185 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F hx inj_cA185 hcyc (x 5 - x 3) (x 5 - x 6) 0
    ?_ ?_ (robUniLex_four_of_mixed ?_ ?_)
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inl hB
    · exact Or.inl hC
    · exact lexPos_D F
    · exact Or.inl hE
    · exact Or.inl hF
    · exact lexPos_G F
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (neg_pos.mpr hH)
    · exact Or.inl (neg_pos.mpr hI)
  · rcases n1 with h | h | h | h
    · exact ⟨(0, 1), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(2, 3), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
  · rcases n2 with h | h | h | h
    · exact ⟨(0, 1), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩
    · exact ⟨(2, 3), by decide, Or.inl (by simpa [cA185] using sub_pos.mpr h)⟩

/-! ## Cell C: rim `![1,2,3,4,6]` (a 5-cycle) -/

/-- The no-double-peak statement of `ndp_of_cross` for the first keys of positions `a b c d`. -/
def NDP (a b c d : ℝ) : Prop := (a < b ∨ c < b ∨ a < d ∨ c < d) ∧ (b < a ∨ d < a ∨ b < c ∨ d < c)

/-- A 5-cycle is `RobUniLex` if each of its five 4-subsets has no weak double peak (first keys). -/
theorem robUniLex_five_of_ndp (z : ZMod 5 → ℝ × ℝ × ℝ)
    (q0 : NDP (z 0).1 (z 1).1 (z 2).1 (z 3).1) (q1 : NDP (z 0).1 (z 1).1 (z 2).1 (z 4).1)
    (q2 : NDP (z 0).1 (z 1).1 (z 3).1 (z 4).1) (q3 : NDP (z 0).1 (z 2).1 (z 3).1 (z 4).1)
    (q4 : NDP (z 1).1 (z 2).1 (z 3).1 (z 4).1) : RobUniLex z := by
  have L : ∀ i j : ZMod 5, (z i).1 < (z j).1 → LexLt3 (z i) (z j) := fun i j h =>
    Or.inl (sub_pos.mpr h)
  unfold NDP at q0 q1 q2 q3 q4
  obtain ⟨a0, b0⟩ := q0
  obtain ⟨a1, b1⟩ := q1
  obtain ⟨a2, b2⟩ := q2
  obtain ⟨a3, b3⟩ := q3
  obtain ⟨a4, b4⟩ := q4
  replace a0 := a0.imp (L 0 1) (Or.imp (L 2 1) (Or.imp (L 0 3) (L 2 3)))
  replace b0 := b0.imp (L 1 0) (Or.imp (L 3 0) (Or.imp (L 1 2) (L 3 2)))
  replace a1 := a1.imp (L 0 1) (Or.imp (L 2 1) (Or.imp (L 0 4) (L 2 4)))
  replace b1 := b1.imp (L 1 0) (Or.imp (L 4 0) (Or.imp (L 1 2) (L 4 2)))
  replace a2 := a2.imp (L 0 1) (Or.imp (L 3 1) (Or.imp (L 0 4) (L 3 4)))
  replace b2 := b2.imp (L 1 0) (Or.imp (L 4 0) (Or.imp (L 1 3) (L 4 3)))
  replace a3 := a3.imp (L 0 2) (Or.imp (L 3 2) (Or.imp (L 0 4) (L 3 4)))
  replace b3 := b3.imp (L 2 0) (Or.imp (L 4 0) (Or.imp (L 2 3) (L 4 3)))
  replace a4 := a4.imp (L 1 2) (Or.imp (L 3 2) (Or.imp (L 1 4) (L 3 4)))
  replace b4 := b4.imp (L 2 1) (Or.imp (L 4 1) (Or.imp (L 2 3) (L 4 3)))
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl]
  all_goals first
    | (rcases a0 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases b0 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases a1 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases b1 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases a2 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases b2 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases a3 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases b3 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases a4 with h | h | h | h <;> simp only [h, true_or, or_true])
    | (rcases b4 with h | h | h | h <;> simp only [h, true_or, or_true])

def cC185 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]

theorem inj_cC185 : Function.Injective cC185 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [cC185]

/-- **s185, cell C on the tie.**  Facet signs at `u = x5 - x3` of tail cell C (hull `052164`),
the tie `⟪x0 - x6, u⟫ = 0`, the five diagonal crossings of the rim pentagon `1,2,3,4,6`
modulo `x0 - x6` and three span relations of `u` modulo `x0 - x6` give `IsRupert`. -/
theorem isRupert_tailC_tie {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : ⟪F.N 5, x 5 - x 3⟫ < 0) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hT : ⟪x 0 - x 6, x 5 - x 3⟫ = 0)
    (X0 : ∃ w1 w2 w3 w4 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ w1 + w3 = w2 + w4 ∧
      w1 • x 1 + w3 • x 3 = w2 • x 2 + w4 • x 4 + κ • (x 0 - x 6))
    (X1 : ∃ w1 w2 w3 w6 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w6 ∧ w1 + w3 = w2 + w6 ∧
      w1 • x 1 + w3 • x 3 = w2 • x 2 + w6 • x 6 + κ • (x 0 - x 6))
    (X2 : ∃ w1 w2 w4 w6 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w4 ∧ 0 < w6 ∧ w1 + w4 = w2 + w6 ∧
      w1 • x 1 + w4 • x 4 = w2 • x 2 + w6 • x 6 + κ • (x 0 - x 6))
    (X3 : ∃ w1 w3 w4 w6 κ : ℝ, 0 < w1 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w6 ∧ w1 + w4 = w3 + w6 ∧
      w1 • x 1 + w4 • x 4 = w3 • x 3 + w6 • x 6 + κ • (x 0 - x 6))
    (X4 : ∃ w2 w3 w4 w6 κ : ℝ, 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w6 ∧ w2 + w4 = w3 + w6 ∧
      w2 • x 2 + w4 • x 4 = w3 • x 3 + w6 • x 6 + κ • (x 0 - x 6))
    (S1 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 2 - x 1) + β • (x 3 - x 1) + κ • (x 0 - x 6))
    (S2 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 2 - x 1) + β • (x 6 - x 1) + κ • (x 0 - x 6))
    (S3 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 4 - x 3) + β • (x 6 - x 3) + κ • (x 0 - x 6)) :
    IsRupert (univ.image x) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨_, _, _, hs1⟩ := S1
  obtain ⟨_, _, _, hs2⟩ := S2
  obtain ⟨_, _, _, hs3⟩ := S3
  have m1 := not_eq3_of_span hx hT hs1
  have m2 := not_eq3_of_span hx hT hs2
  have m3 := not_eq3_of_span hx hT hs3
  obtain ⟨_, _, _, _, _, p1, p2, p3, p4, hw0, r0⟩ := X0
  have n0 : NDP _ _ _ _ := ndp_of_cross p1 p2 p3 p4 hw0 (depth_cross hT r0) (by
    rintro ⟨e1, e2, -⟩; exact m1 ⟨e1.symm, e2.trans e1.symm⟩)
  obtain ⟨_, _, _, _, _, p1, p2, p3, p4, hw1, r1⟩ := X1
  have n1 : NDP _ _ _ _ := ndp_of_cross p1 p2 p3 p4 hw1 (depth_cross hT r1) (by
    rintro ⟨e1, e2, -⟩; exact m1 ⟨e1.symm, e2.trans e1.symm⟩)
  obtain ⟨_, _, _, _, _, p1, p2, p3, p4, hw2, r2⟩ := X2
  have n2 : NDP _ _ _ _ := ndp_of_cross p1 p2 p3 p4 hw2 (depth_cross hT r2) (by
    rintro ⟨e1, -, e3⟩; exact m2 ⟨e1.symm, e3.trans e1.symm⟩)
  obtain ⟨_, _, _, _, _, p1, p2, p3, p4, hw3, r3⟩ := X3
  have n3 : NDP _ _ _ _ := ndp_of_cross p1 p2 p3 p4 hw3 (depth_cross hT r3) (by
    rintro ⟨-, e2, e3⟩; exact m3 ⟨e2, e3⟩)
  obtain ⟨_, _, _, _, _, p1, p2, p3, p4, hw4, r4⟩ := X4
  have n4 : NDP _ _ _ _ := ndp_of_cross p1 p2 p3 p4 hw4 (depth_cross hT r4) (by
    rintro ⟨-, e2, e3⟩; exact m3 ⟨e2, e3⟩)
  let U0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}
  let Dn0 : Finset (Fin 9) := {5, 7, 8}
  have hcyc : S0xCycUD s0x_S24 cC185 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F hx inj_cC185 hcyc (x 5 - x 3)
    (x 5 - x 6) 0 ?_ ?_ (robUniLex_five_of_ndp _ n0 n1 n2 n3 n4)
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hA
    · exact Or.inl hB
    · exact Or.inl hC
    · exact lexPos_D F
    · exact Or.inl hE
    · exact lexPos_G F
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr hF)
    · exact Or.inl (neg_pos.mpr hH)
    · exact Or.inl (neg_pos.mpr hI)

end Minimality.TailTieEO
