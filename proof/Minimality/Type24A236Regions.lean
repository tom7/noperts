module

public import Minimality.Type24A236Germ
public import Minimality.M4Type24
public import Minimality.Type24CorePieces5

/-!
# Type24A236Regions: sign-only region lemmas for the wall `A2.t7_32_62` (A2T7LEAN)

nopert229 notes/A2T7-MECHANISM.md (statements A-E, section 2; "Lean status" section).  The wall is
`[E₀, E₁] = [x₃ - x₂, x₆ - x₂]`, the segment point with parameter `l` is `a236Seg x l = (1 - l) E₀ + l E₁`.
The facet forms of the wall are `016, 0345, 046, 346` (`F.N 1, 3, 4, 8`).  Automatic letters (no hypothesis):
`346 > 0` on the whole wall (`a236_N8_seg`), `016 > 0` at `E₁`, `0345 > 0` at `E₀`, `046 > 0` at `E₁`.

Explicit points (frame at `1`, oblique coordinates `a_v, b_v, c_v = oblX0, oblX2, oblX6`):
* `a2u x = (x₀ - x₁) + ω₃ (x₆ - x₁)` (the `016` corner): for `b₃ > 1` it is a positive multiple of the wall point
  with `l = lU = (b₃ - 1) / b₃` (`a236Seg_lU`); `016` vanishes there (`a2u_N1`), `046 > 0` (`a2u_N4`), and
  `Q(a2u) = det24 · (b₃ - b₅)` (`det3_Q_a2u`), so `⟪a236Q, a2u⟫ = det24² (b₃ - b₅)`.
* `a2v3 x F = a236Seg x l3` (the `0345` corner), `l3 = φ₃(E₀) / (φ₃(E₀) - φ₃(E₁))`, in `(0, 1)` iff
  `φ₃(E₁) < 0` (`φ₃(E₀) > 0` is automatic); `φ₃(a2v3) = 0`.
* `a2wQ x = a236Seg x lQ`, `lQ = q₀ / (q₀ - q₁)`, `qᵢ = ⟪a236Q, Eᵢ⟫`: the point of the wall where
  `Q = det(x₅ - x₃, x₁ - x₆, ·)` vanishes; in `(0, 1)` iff `q₀ q₁ < 0`.

Statements (each gives `¬ A236E x F`; on the `π_24` twin apply them to `(x ∘ Sym.pi24, Sym.sym24 F)`; then
`holeLeaf_false_of_not_a236E` closes the hole point):
* `not_a236E_of_A`: `b₃ > 1`, `b₃ > b₅`, `z₀ < z₃`, `z₀ < z₆` at `a2u`, `φ₃(a2u) > 0` (QD0 germ at the `016` corner).
* `not_a236E_of_B`: `b₃ > 1`, `z₀ < z₅`, `z₀ < z₃` at `a2u`, `φ₃(a2u) > 0` (T2C = T53 germ at the `016` corner).
* `not_a236E_of_C`: `φ₃(E₁) < 0`, `z₀ < z₁`, `φ₁ > 0`, `φ₄ > 0` at `a2v3` (Z germ at the `0345` corner).
* `not_a236E_of_D`: `q₀ q₁ < 0`, `φ₁, φ₃, φ₄ > 0`, `z₀ < z₃`, `z₀ < z₆` at `a2wQ` (QD0 germ at `w_Q`).
* Smaller germs: generic `a236Piece_at_u / _v3 / _wQ / _E0 / _E1` and the named census cases.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## The wall segment and the automatic letters -/

/-- The point of the `236` wall of `A2` with parameter `l`: `(1 - l) (x₃ - x₂) + l (x₆ - x₂)`. -/
noncomputable def a236Seg (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ := (1 - l) • (x 3 - x 2) + l • (x 6 - x 2)

theorem inner_a236Seg (n : ℝ³) (l : ℝ) :
    ⟪n, a236Seg x l⟫ = (1 - l) * ⟪n, x 3 - x 2⟫ + l * ⟪n, x 6 - x 2⟫ := by
  rw [a236Seg, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- `346` is in front on the whole wall: `φ₈ = -f₈(x₂)` at every wall point. -/
theorem a236_N8_seg (F : S0xFac 9 s0x_S24 x) (l : ℝ) : 0 < ⟪F.N 8, a236Seg x l⟫ := by
  rw [inner_a236Seg, F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
  have := F.neg 8 2 (by decide)
  nlinarith

theorem a236_N1_E1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)]

theorem a236_N3_E0 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
  rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)]

theorem a236_N4_E1 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]

/-! ## Germ at a positive multiple of a wall point -/

/-- Germ towards `E₁` at a wall point `a236Seg x l₁ = c • p` (`c > 0`, `0 ≤ l₁ < 1`), letters read at `p`. -/
theorem a236Piece_of_germ_rise_smul (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) {l1 c : ℝ} {p : ℝ³}
    (h0 : 0 ≤ l1) (h1 : l1 < 1) (hc : 0 < c) (hp : a236Seg x l1 = c • p)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) P i, p⟫ ∨
      (⟪Sum.elim (a236Fac F) P i, p⟫ = 0 ∧ 0 < ⟪Sum.elim (a236Fac F) P i, x 6 - x 2⟫)) :
    A236Piece F P := by
  refine a236Piece_of_germ_rise F P h0 h1 fun i => ?_
  have e : ⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ =
      c * ⟪Sum.elim (a236Fac F) P i, p⟫ := by
    rw [show (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2) = a236Seg x l1 from rfl, hp, real_inner_smul_right]
  rw [e]
  rcases h i with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos hc h)
  · exact Or.inr ⟨by rw [h, mul_zero], h'⟩

/-- Germ towards `E₀` at a wall point `a236Seg x l₁ = c • p` (`c > 0`, `0 < l₁ ≤ 1`), letters read at `p`. -/
theorem a236Piece_of_germ_fall_smul (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) {l1 c : ℝ} {p : ℝ³}
    (h0 : 0 < l1) (h1 : l1 ≤ 1) (hc : 0 < c) (hp : a236Seg x l1 = c • p)
    (h : ∀ i, 0 < ⟪Sum.elim (a236Fac F) P i, p⟫ ∨
      (⟪Sum.elim (a236Fac F) P i, p⟫ = 0 ∧ 0 < ⟪Sum.elim (a236Fac F) P i, x 3 - x 2⟫)) :
    A236Piece F P := by
  refine a236Piece_of_germ_fall F P h0 h1 fun i => ?_
  have e : ⟪Sum.elim (a236Fac F) P i, (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2)⟫ =
      c * ⟪Sum.elim (a236Fac F) P i, p⟫ := by
    rw [show (1 - l1) • (x 3 - x 2) + l1 • (x 6 - x 2) = a236Seg x l1 from rfl, hp, real_inner_smul_right]
  rw [e]
  rcases h i with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos hc h)
  · exact Or.inr ⟨by rw [h, mul_zero], h'⟩

/-! ## The `016` corner `u = x₀ + ω₃ x₆` (frame at `1`) -/

/-- The `016` corner of the wall, `(x₀ - x₁) + ω₃ (x₆ - x₁)` (A2T7MECH `u`). -/
noncomputable def a2u (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 1) + omega3 x • (x 6 - x 1)

/-- The wall parameter of the `016` corner: `(b₃ - 1) / b₃`. -/
noncomputable def lU (x : Fin 7 → ℝ³) : ℝ := (oblX2 x 3 - 1) / oblX2 x 3

private theorem rep_sub (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  rw [(M4.type24OfFac F).rep v]; abel

theorem lU_mem (hb3 : 1 < oblX2 x 3) : 0 < lU x ∧ lU x < 1 := by
  have hb : 0 < oblX2 x 3 := by linarith
  refine ⟨div_pos (by linarith) hb, (div_lt_one hb).2 (by linarith)⟩

/-- `a₃ u = (x₃ - x₂) + (b₃ - 1)(x₆ - x₂)`. -/
theorem a2u_smul (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 • a2u x = (x 3 - x 2) + (oblX2 x 3 - 1) • (x 6 - x 2) := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have hω : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    rw [omega3]; field_simp
  rw [a2u, smul_add, smul_smul, hω, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
    show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, rep_sub F 3]
  module

/-- **The `016` corner is on the open wall:** `a236Seg x (lU x) = (a₃ / b₃) • a2u x` (`b₃ > 1`). -/
theorem a236Seg_lU (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) :
    a236Seg x (lU x) = (oblX0 x 3 / oblX2 x 3) • a2u x := by
  have hb : oblX2 x 3 ≠ 0 := by positivity
  have e1 : 1 - lU x = 1 / oblX2 x 3 := by rw [lU]; field_simp; ring
  rw [show (oblX0 x 3 / oblX2 x 3) • a2u x = (1 / oblX2 x 3) • (oblX0 x 3 • a2u x) by
    rw [smul_smul]; congr 1; ring, a2u_smul F, a236Seg, e1, lU, smul_add, smul_smul]
  congr 2
  field_simp

theorem omega3_pos_of_b3 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) : 0 < omega3 x := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have hc3 : 0 < oblX6 x 3 := (M4.type24OfFac F).X6_pos (by decide)
  exact div_pos (by linarith) ha3

/-- `016` vanishes at `u`. -/
theorem a2u_N1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, a2u x⟫ = 0 := by
  rw [a2u, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 1 0 (by decide),
    F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

/-- `046` is in front at `u` (`φ₄(u) = -(1 + ω₃) f₄(x₁)`, `ω₃ > 0`). -/
theorem a2u_N4 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) : 0 < ⟪F.N 4, a2u x⟫ := by
  rw [a2u, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 4 0 (by decide),
    F.zero 4 6 (by decide)]
  have := F.neg 4 1 (by decide)
  have := omega3_pos_of_b3 F hb3
  nlinarith

/-- **`Q(u) = det24 · (b₃ - b₅)`** (`Q = det(x₅ - x₃, x₁ - x₆, ·)`). -/
theorem det3_Q_a2u (F : S0xFac 9 s0x_S24 x) :
    Split.det3 (x 5 - x 3) (x 1 - x 6) (a2u x) = det24 x * (oblX2 x 3 - oblX2 x 5) := by
  have e1 : x 5 - x 3 = (oblX0 x 5 - oblX0 x 3) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, rep_sub F 5, rep_sub F 3]; module
  have e2 : x 1 - x 6 = (-1 : ℝ) • (x 6 - x 1) := by rw [neg_one_smul, neg_sub]
  rw [e1, e2, a2u, det24]
  generalize x 0 - x 1 = A
  generalize x 2 - x 1 = B
  generalize x 6 - x 1 = C
  simp only [Split.det3, vol3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `⟪a236Q, u⟫ = det24² (b₃ - b₅)`. -/
theorem a236Q_a2u (F : S0xFac 9 s0x_S24 x) :
    ⟪a236Q x, a2u x⟫ = det24 x ^ 2 * (oblX2 x 3 - oblX2 x 5) := by
  rw [inner_a236Q, det3_Q_a2u F]; ring

/-- **Generic germ at the `016` corner:** `b₃ > 1`, `φ₃(u) > 0` and the piece forms `> 0` at `u`. -/
theorem a236Piece_at_u (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) (hb3 : 1 < oblX2 x 3)
    (hN3 : 0 < ⟪F.N 3, a2u x⟫) (hP : ∀ j, 0 < ⟪P j, a2u x⟫) : A236Piece F P := by
  obtain ⟨hl0, hl1⟩ := lU_mem hb3
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have hc : 0 < oblX0 x 3 / oblX2 x 3 := div_pos ha3 (by linarith)
  refine a236Piece_of_germ_rise_smul F P hl0.le hl1 hc (a236Seg_lU F hb3) fun i => ?_
  rcases i with t | j
  · fin_cases t
    · exact Or.inr ⟨a2u_N1 F, a236_N1_E1 F⟩
    · exact Or.inl hN3
    · exact Or.inl (a2u_N4 F hb3)
    · left
      have h8 := a236_N8_seg F (lU x)
      rw [a236Seg_lU F hb3, real_inner_smul_right] at h8
      exact pos_of_mul_pos_right h8 hc.le
  · exact Or.inl (hP j)

/-- **Statement A (QD0 germ at the `016` corner):** `b₃ > 1`, `b₃ > b₅`, `z₀ < z₃` and `z₀ < z₆` at `u`, `φ₃(u) > 0`
give `¬ A236E x F`.  (`φ₁(u) = 0` rising, `φ₄(u) > 0`, `φ₈ > 0` are automatic; `Q(u) > 0` is `b₃ > b₅`.) -/
theorem not_a236E_of_A (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hb5 : oblX2 x 5 < oblX2 x 3)
    (h03 : 0 < ⟪x 3 - x 0, a2u x⟫) (h06 : 0 < ⟪x 6 - x 0, a2u x⟫) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F := by
  have hd : det24 x ≠ 0 := (M4.type24OfFac F).det_ne
  have hQ : 0 < ⟪a236Q x, a2u x⟫ := by
    rw [a236Q_a2u F]; exact mul_pos (by positivity) (by linarith)
  refine fun hE => hE.2.2.2.2.2 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j
  · exact hQ
  · exact h03
  · exact h06

/-- **Statement B (T2C = T53 germ at the `016` corner):** `b₃ > 1`, `z₀ < z₅` and `z₀ < z₃` at `u`, `φ₃(u) > 0`. -/
theorem not_a236E_of_B (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h05 : 0 < ⟪x 5 - x 0, a2u x⟫) (h03 : 0 < ⟪x 3 - x 0, a2u x⟫) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ A236E x F := by
  refine fun hE => hE.2.2.1 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j
  · exact h05
  · exact h03

/-- `Z` germ at the `016` corner (`z₀ < z₁` at `u`). -/
theorem not_a236E_of_Z_at_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h01 : 0 < ⟪x 1 - x 0, a2u x⟫) : ¬ A236E x F := by
  refine fun hE => hE.1 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j; exact h01

/-- `T56` germ at the `016` corner (`z₀ < z₅`, `z₀ < z₆` at `u`). -/
theorem not_a236E_of_T56_at_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h05 : 0 < ⟪x 5 - x 0, a2u x⟫) (h06 : 0 < ⟪x 6 - x 0, a2u x⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.1 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j
  · exact h05
  · exact h06

/-- `R3` germ at the `016` corner (`z₆ < z₃ < z₅` at `u`). -/
theorem not_a236E_of_R3_at_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h63 : 0 < ⟪x 3 - x 6, a2u x⟫) (h35 : 0 < ⟪x 5 - x 3, a2u x⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.2.2.1 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j
  · exact h63
  · exact h35

/-- `R5` germ at the `016` corner (`z₃ < z₆ < z₁` at `u`). -/
theorem not_a236E_of_R5_at_u (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h36 : 0 < ⟪x 6 - x 3, a2u x⟫) (h61 : 0 < ⟪x 1 - x 6, a2u x⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.2.2.2.1 (a236Piece_at_u F _ hb3 hN3 fun j => ?_)
  fin_cases j
  · exact h36
  · exact h61

/-! ## The `0345` corner `v₃` -/

/-- The wall parameter of the `0345` corner: `φ₃(E₀) / (φ₃(E₀) - φ₃(E₁))`. -/
noncomputable def l3 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 3, x 3 - x 2⟫ / (⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫)

/-- The `0345` corner of the wall (A2T7MECH `v₃`). -/
noncomputable def a2v3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ := a236Seg x (l3 F)

theorem l3_mem (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) : 0 < l3 F ∧ l3 F < 1 := by
  have h0 := a236_N3_E0 F
  exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem a2v3_N3 (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) : ⟪F.N 3, a2v3 x F⟫ = 0 := by
  have h0 := a236_N3_E0 F
  have hne : ⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ ≠ 0 := by linarith
  rw [a2v3, inner_a236Seg, l3]
  field_simp
  ring

/-- **Generic germ at the `0345` corner:** `φ₃(E₁) < 0`, `φ₁(v₃) > 0`, `φ₄(v₃) > 0`, piece forms `> 0` at `v₃`. -/
theorem a236Piece_at_v3 (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (hN1 : 0 < ⟪F.N 1, a2v3 x F⟫) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫) (hP : ∀ j, 0 < ⟪P j, a2v3 x F⟫) :
    A236Piece F P := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  refine a236Piece_of_germ_fall_smul F P hl0 hl1.le one_pos (one_smul ℝ _).symm fun i => ?_
  rcases i with t | j
  · fin_cases t
    · exact Or.inl hN1
    · exact Or.inr ⟨a2v3_N3 F h3, a236_N3_E0 F⟩
    · exact Or.inl hN4
    · exact Or.inl (a236_N8_seg F _)
  · exact Or.inl (hP j)

/-- **Statement C (Z germ at the `0345` corner):** `φ₃(E₁) < 0` (`n_C < n_B`), `z₀ < z₁`, `φ₁ > 0`, `φ₄ > 0` at `v₃`. -/
theorem not_a236E_of_C (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (h01 : 0 < ⟪x 1 - x 0, a2v3 x F⟫) (hN1 : 0 < ⟪F.N 1, a2v3 x F⟫) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫) :
    ¬ A236E x F := by
  refine fun hE => hE.1 (a236Piece_at_v3 F _ h3 hN1 hN4 fun j => ?_)
  fin_cases j; exact h01

/-- `QD0` germ at the `0345` corner (`Q > 0`, `z₀ < z₃`, `z₀ < z₆` at `v₃`). -/
theorem not_a236E_of_QD0_at_v3 (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (hN1 : 0 < ⟪F.N 1, a2v3 x F⟫) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫) (hQ : 0 < ⟪a236Q x, a2v3 x F⟫)
    (h03 : 0 < ⟪x 3 - x 0, a2v3 x F⟫) (h06 : 0 < ⟪x 6 - x 0, a2v3 x F⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.2.2.2.2 (a236Piece_at_v3 F _ h3 hN1 hN4 fun j => ?_)
  fin_cases j
  · exact hQ
  · exact h03
  · exact h06

/-! ## The point `w_Q` where `Q` vanishes on the wall -/

/-- The wall parameter of `w_Q`: `q₀ / (q₀ - q₁)`, `qᵢ = ⟪a236Q, Eᵢ⟫`. -/
noncomputable def lQ (x : Fin 7 → ℝ³) : ℝ :=
  ⟪a236Q x, x 3 - x 2⟫ / (⟪a236Q x, x 3 - x 2⟫ - ⟪a236Q x, x 6 - x 2⟫)

/-- The point of the wall where `Q = det(x₅ - x₃, x₁ - x₆, ·)` vanishes (A2T7MECH `w_Q`). -/
noncomputable def a2wQ (x : Fin 7 → ℝ³) : ℝ³ := a236Seg x (lQ x)

theorem lQ_mem (hq : ⟪a236Q x, x 3 - x 2⟫ * ⟪a236Q x, x 6 - x 2⟫ < 0) : 0 < lQ x ∧ lQ x < 1 := by
  rw [lQ]
  rcases lt_or_gt_of_ne (show ⟪a236Q x, x 3 - x 2⟫ ≠ 0 by rintro h; rw [h, zero_mul] at hq; exact lt_irrefl _ hq)
    with h0 | h0
  · have h1 : 0 < ⟪a236Q x, x 6 - x 2⟫ := by nlinarith
    exact ⟨div_pos_of_neg_of_neg h0 (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  · have h1 : ⟪a236Q x, x 6 - x 2⟫ < 0 := by nlinarith
    exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem a2wQ_Q (hq : ⟪a236Q x, x 3 - x 2⟫ * ⟪a236Q x, x 6 - x 2⟫ < 0) : ⟪a236Q x, a2wQ x⟫ = 0 := by
  have hne : ⟪a236Q x, x 3 - x 2⟫ - ⟪a236Q x, x 6 - x 2⟫ ≠ 0 := by
    intro h
    have : ⟪a236Q x, x 3 - x 2⟫ = ⟪a236Q x, x 6 - x 2⟫ := by linarith
    rw [this] at hq; nlinarith
  rw [a2wQ, inner_a236Seg, lQ]
  field_simp
  ring

/-- **Generic piece at `w_Q`** (all forms strictly positive there; no germ). -/
theorem a236Piece_at_wQ (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³)
    (hq : ⟪a236Q x, x 3 - x 2⟫ * ⟪a236Q x, x 6 - x 2⟫ < 0) (hN1 : 0 < ⟪F.N 1, a2wQ x⟫)
    (hN3 : 0 < ⟪F.N 3, a2wQ x⟫) (hN4 : 0 < ⟪F.N 4, a2wQ x⟫) (hP : ∀ j, 0 < ⟪P j, a2wQ x⟫) :
    A236Piece F P := by
  obtain ⟨hl0, hl1⟩ := lQ_mem hq
  refine a236Piece_of_germ_rise_smul F P hl0.le hl1 one_pos (one_smul ℝ _).symm fun i => ?_
  rcases i with t | j
  · fin_cases t
    · exact Or.inl hN1
    · exact Or.inl hN3
    · exact Or.inl hN4
    · exact Or.inl (a236_N8_seg F _)
  · exact Or.inl (hP j)

/-- **Statement D (QD0 germ at `w_Q`):** `q₀ q₁ < 0` (`Q` changes sign on the open wall), `φ₁, φ₃, φ₄ > 0`,
`z₀ < z₃`, `z₀ < z₆` at `w_Q`.  Both directions (`Q` rising: germ towards `E₁`; falling: towards `E₀`). -/
theorem not_a236E_of_D (F : S0xFac 9 s0x_S24 x) (hq : ⟪a236Q x, x 3 - x 2⟫ * ⟪a236Q x, x 6 - x 2⟫ < 0)
    (hN1 : 0 < ⟪F.N 1, a2wQ x⟫) (hN3 : 0 < ⟪F.N 3, a2wQ x⟫) (hN4 : 0 < ⟪F.N 4, a2wQ x⟫)
    (h03 : 0 < ⟪x 3 - x 0, a2wQ x⟫) (h06 : 0 < ⟪x 6 - x 0, a2wQ x⟫) : ¬ A236E x F := by
  obtain ⟨hl0, hl1⟩ := lQ_mem hq
  have hQ0 := a2wQ_Q hq
  have key : ∀ i, 0 < ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, a2wQ x⟫ ∨
      ⟪Sum.elim (a236Fac F) ![a236Q x, x 3 - x 0, x 6 - x 0] i, a2wQ x⟫ = 0 ∧
        i = Sum.inr 0 := by
    intro i
    rcases i with t | j
    · left; fin_cases t
      · exact hN1
      · exact hN3
      · exact hN4
      · exact a236_N8_seg F _
    · fin_cases j
      · exact Or.inr ⟨hQ0, rfl⟩
      · exact Or.inl h03
      · exact Or.inl h06
  intro hE
  apply hE.2.2.2.2.2
  rcases lt_or_gt_of_ne (show ⟪a236Q x, x 3 - x 2⟫ ≠ 0 by rintro h; rw [h, zero_mul] at hq; exact lt_irrefl _ hq)
    with h0 | h0
  · have h1 : 0 < ⟪a236Q x, x 6 - x 2⟫ := by nlinarith
    refine a236Piece_of_germ_rise_smul F _ hl0.le hl1 one_pos (one_smul ℝ _).symm fun i => ?_
    rcases key i with h | ⟨h, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h1⟩
  · refine a236Piece_of_germ_fall_smul F _ hl0 hl1.le one_pos (one_smul ℝ _).symm fun i => ?_
    rcases key i with h | ⟨h, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h0⟩

/-! ## Germs at the wall ends -/

/-- **Generic germ at `E₀`** (`b₃ ≤ 1`: the face starts at `E₀`): `φ₄(E₀) ≥ 0` and the piece forms `> 0` at `E₀`. -/
theorem a236Piece_at_E0 (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) (hb3 : oblX2 x 3 ≤ 1)
    (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫) (hP : ∀ j, 0 < ⟪P j, x 3 - x 2⟫) : A236Piece F P := by
  have hseg : a236Seg x 0 = (1 : ℝ) • (x 3 - x 2) := by rw [a236Seg]; simp
  have h1E0 : 0 ≤ ⟪F.N 1, x 3 - x 2⟫ := by
    have e := rep_sub F 3
    have h3 : F.f 1 (x 3) - F.f 1 (x 1) = oblX2 x 3 * (F.f 1 (x 2) - F.f 1 (x 1)) := by
      rw [← F.inner_sub, e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub, F.zero 1 0 (by decide),
        F.zero 1 6 (by decide), F.zero 1 1 (by decide)]
      ring
    rw [F.inner_sub]
    rw [F.zero 1 1 (by decide)] at h3
    have := F.neg 1 2 (by decide)
    nlinarith
  refine a236Piece_of_germ_rise_smul F P le_rfl one_pos one_pos hseg fun i => ?_
  rcases i with t | j
  · fin_cases t
    · rcases h1E0.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, a236_N1_E1 F⟩
    · exact Or.inl (a236_N3_E0 F)
    · rcases hN4.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, a236_N4_E1 F⟩
    · left
      have h8 := a236_N8_seg F 0
      rwa [hseg, one_smul] at h8
  · exact Or.inl (hP j)

/-- **Generic germ at `E₁`** (`φ₃(E₁) ≥ 0`, i.e. `n_C ≥ n_B`: the face ends at `E₁`): piece forms `> 0` at `E₁`. -/
theorem a236Piece_at_E1 (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³) (hN3 : 0 ≤ ⟪F.N 3, x 6 - x 2⟫)
    (hP : ∀ j, 0 < ⟪P j, x 6 - x 2⟫) : A236Piece F P := by
  have hseg : a236Seg x 1 = (1 : ℝ) • (x 6 - x 2) := by rw [a236Seg]; simp
  refine a236Piece_of_germ_fall_smul F P one_pos le_rfl one_pos hseg fun i => ?_
  rcases i with t | j
  · fin_cases t
    · exact Or.inl (a236_N1_E1 F)
    · rcases hN3.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, a236_N3_E0 F⟩
    · exact Or.inl (a236_N4_E1 F)
    · left
      have h8 := a236_N8_seg F 1
      rwa [hseg, one_smul] at h8
  · exact Or.inl (hP j)

/-- `T53` germ at `E₀`. -/
theorem not_a236E_of_T53_at_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    (h05 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) (h03 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.2.1 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
  fin_cases j
  · exact h05
  · exact h03

/-- `QD0` germ at `E₀`. -/
theorem not_a236E_of_QD0_at_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    (hQ : 0 < ⟪a236Q x, x 3 - x 2⟫) (h03 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫) (h06 : 0 < ⟪x 6 - x 0, x 3 - x 2⟫) :
    ¬ A236E x F := by
  refine fun hE => hE.2.2.2.2.2 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
  fin_cases j
  · exact hQ
  · exact h03
  · exact h06

/-- `Z` germ at `E₀`. -/
theorem not_a236E_of_Z_at_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    (h01 : 0 < ⟪x 1 - x 0, x 3 - x 2⟫) : ¬ A236E x F := by
  refine fun hE => hE.1 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
  fin_cases j; exact h01

/-- `R3` germ at `E₀`. -/
theorem not_a236E_of_R3_at_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) (hN4 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    (h63 : 0 < ⟪x 3 - x 6, x 3 - x 2⟫) (h35 : 0 < ⟪x 5 - x 3, x 3 - x 2⟫) : ¬ A236E x F := by
  refine fun hE => hE.2.2.2.1 (a236Piece_at_E0 F _ hb3 hN4 fun j => ?_)
  fin_cases j
  · exact h63
  · exact h35

/-- `QD0` germ at `E₁`. -/
theorem not_a236E_of_QD0_at_E1 (F : S0xFac 9 s0x_S24 x) (hN3 : 0 ≤ ⟪F.N 3, x 6 - x 2⟫)
    (hQ : 0 < ⟪a236Q x, x 6 - x 2⟫) (h03 : 0 < ⟪x 3 - x 0, x 6 - x 2⟫) (h06 : 0 < ⟪x 6 - x 0, x 6 - x 2⟫) :
    ¬ A236E x F := by
  refine fun hE => hE.2.2.2.2.2 (a236Piece_at_E1 F _ hN3 fun j => ?_)
  fin_cases j
  · exact hQ
  · exact h03
  · exact h06

/-! ## Closing the hole point -/

/-- A hole point (`OB1`) has `A236E` on `x` and on the twin, so any statement above on either side closes it. -/
theorem holeLeaf_false_of_not_a236E {F : S0xFac 9 s0x_S24 x} (hF : HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (h : ¬ A236E x F ∨ ¬ A236E (x ∘ Sym.pi24) (Sym.sym24 F)) : False :=
  h.elim (· (holeLeaf_a236E hF hO)) (· (holeLeaf_a236E_twin hF hO))

/-! ## The core cover narrowed to `A236E` on both sides

The statements above give `¬ A236E`, not `¬ WallE_cellA2_t7_32_62` directly (the bridge
`OB1 → WallE_cellA2_t7_32_62 x F → A236E x F` is EXACT on the A2T7MECH pool, 0 exceptions in 94636 sides, but not
in Lean).  Every hole point has `A236E` on both sides (`holeLeaf_a236E`, `_twin`), so the open core cover may assume
it: `CoreCoverA` is `CoreCover'` with the two `A236E` hypotheses added, and it still closes `OpenOB1`.  On the regions
of statements A-D and the smaller germs (on `x` or on the twin) the `CoreCoverA` goal is discharged by
`coreCoverA_goal_of_not_a236E`. -/

/-- **[OPEN] `CoreCoverA`**: on `CbarIn`, `OB1`, with `A236E` on `x` and on the `π_24` twin, `CoreWallE'` is
impossible. -/
def CoreCoverA : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → ¬ CoreWallE' x F

theorem coreCoverA_of_coreCover' (h : CoreCover') : CoreCoverA :=
  fun x F hC hO _ _ => h x F hC hO

/-- `CoreCoverA` closes `OpenOB1`. -/
theorem openOB1_of_coreCoverA (h : CoreCoverA) : OpenOB1 := fun x F hO hF =>
  have hL := holeLeaf_of_holeFull hF
  h x F hL.1 hO (holeLeaf_a236E hL hO) (holeLeaf_a236E_twin hL hO)
    (coreWallE'_of_allWallE2S (holeLeaf_allWallE2S hL))

/-- A region statement (`¬ A236E` on `x` or on the twin) discharges the `CoreCoverA` goal at that point. -/
theorem coreCoverA_goal_of_not_a236E {F : S0xFac 9 s0x_S24 x}
    (h : ¬ A236E x F ∨ ¬ A236E (x ∘ Sym.pi24) (Sym.sym24 F)) :
    A236E x F → A236E (x ∘ Sym.pi24) (Sym.sym24 F) → ¬ CoreWallE' x F :=
  fun h1 h2 _ => h.elim (· h1) (· h2)

end Minimality.T24.Cell
