module

public import Minimality.LexCell
public import Minimality.TailLam2Split
public import Minimality.TailClassALits
public import Minimality.TailK1cTies
public import Minimality.RimCellClosed
public import Minimality.TailR0Cells
public import Minimality.TailR0Walls

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# s603: head altitude closer `AltA12t` (wall 126, rim `0 4 6 2 5`), REPORT601 Lean spec

View `B = β (x2 - x1) + γ (x6 - x1)` with `β = G22 - G12`, `γ = G11 - G12` (`G = Gm x`): it lies on
the facet-126 wall and `⟪x2 - x1, B⟫ = ⟪x6 - x1, B⟫ = D12`.  Depths (relative to `x1`):
`-g0 Y_j0 + D12 (Y_j1 + Y_j2)`.  The tie `x2 = x6` is broken along `±(x2 - x6)` (the wall
direction orthogonal to `B`), facet 5 is decided at the third level by `x0 - x1`.
-/

namespace Minimality.HeadAltitude

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.LexCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.TailR0Walls

variable {x : Fin 7 → ℝ³}

/-! ### 0. Lexicographic order on triples and 5-cycles -/

/-- Lex lexKey3 of a triple. -/
def lexKey3 (p : ℝ × ℝ × ℝ) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (p.1, toLex (p.2.1, p.2.2))

theorem lexLt3_iff_key (p q : ℝ × ℝ × ℝ) : LexLt3 p q ↔ lexKey3 p < lexKey3 q := by
  unfold LexLt3 LexPos3 lexKey3
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp only [sub_pos, sub_eq_zero]
  constructor
  · rintro (h | ⟨h1, h | ⟨h2, h⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, Or.inl h⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h⟩⟩
  · rintro (h | ⟨h1, h | ⟨h2, h⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, Or.inl h⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h⟩⟩

theorem z5_cases : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by decide

theorem z5_table :
    (1 : ZMod 5) + 1 = 2 ∧ (1 : ZMod 5) + 2 = 3 ∧ (1 : ZMod 5) + 3 = 4 ∧ (1 : ZMod 5) + 4 = 0 ∧
    (2 : ZMod 5) + 1 = 3 ∧ (2 : ZMod 5) + 2 = 4 ∧ (2 : ZMod 5) + 3 = 0 ∧ (2 : ZMod 5) + 4 = 1 ∧
    (3 : ZMod 5) + 1 = 4 ∧ (3 : ZMod 5) + 2 = 0 ∧ (3 : ZMod 5) + 3 = 1 ∧ (3 : ZMod 5) + 4 = 2 ∧
    (4 : ZMod 5) + 1 = 0 ∧ (4 : ZMod 5) + 2 = 1 ∧ (4 : ZMod 5) + 3 = 2 ∧ (4 : ZMod 5) + 4 = 3 := by
  decide

/-- No alternating quadruple on a 5-cycle with `k1 < k2 < k3`, `k0 < k2`, `k0 < k1 ∨ k0 < k4`. -/
theorem noAlt5 {α : Type*} [LinearOrder α] (k : ZMod 5 → α)
    (h12 : k 1 < k 2) (h23 : k 2 < k 3) (h02 : k 0 < k 2) (h0 : k 0 < k 1 ∨ k 0 < k 4)
    (B : ZMod 5) (b c d : ℕ) (hb : 0 < b) (hbc : b < c) (hcd : c < d) (hd : d < 5) :
    k B < k (B + b) ∨ k (B + c) < k (B + b) ∨ k B < k (B + d) ∨ k (B + c) < k (B + d) := by
  obtain ⟨t11, t12, t13, t14, t21, t22, t23, t24, t31, t32, t33, t34, t41, t42, t43, t44⟩ :=
    z5_table
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨g1w, g2w, g3, g4⟩ := hcon
  rcases z5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, t11, t12, t13, t14, t21, t22, t23, t24,
    t31, t32, t33, t34, t41, t42, t43, t44] at g1w g2w g3 g4 <;>
  rcases h0 with h0 | h0 <;> order

/-- 5-cycle lex robust unimodality: `z1 < z2 < z3`, `z0 < z2`, `z0 < z1 ∨ z0 < z4`. -/
theorem robUniLex5 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h12 : LexLt3 (z 1) (z 2)) (h23 : LexLt3 (z 2) (z 3)) (h02 : LexLt3 (z 0) (z 2))
    (h0 : LexLt3 (z 0) (z 1) ∨ LexLt3 (z 0) (z 4)) : RobUniLex z := by
  intro B b c d hb hbc hcd hd
  simp only [lexLt3_iff_key] at h12 h23 h02 h0 ⊢
  exact noAlt5 (fun i => lexKey3 (z i)) h12 h23 h02 h0 B b c d hb hbc hcd hd

/-! ### 1. Facet functionals in frame coordinates (`v = (v0, v1, v2)` along `x0-x1, x2-x1, x6-x1`) -/

/-- The facet value of `F.N t` along the frame vector `v`. -/
noncomputable def facPhi (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) : ℝ :=
  v0 * (F.f t (x 0) - F.f t (x 1)) + v1 * (F.f t (x 2) - F.f t (x 1)) +
    v2 * (F.f t (x 6) - F.f t (x 1))

theorem inner_N_frame (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) :
    ⟪F.N t, v0 • (x 0 - x 1) + v1 • (x 2 - x 1) + v2 • (x 6 - x 1)⟫ = facPhi F t v0 v1 v2 := by
  simp only [inner_add_right, inner_smul_right, F.inner_sub, facPhi]

theorem facPhi6 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * facPhi F 6 v0 v1 v2 = (-F.f 6 (x 1)) *
      ((-Yf x 5 1 * Yf x 3 2 + Yf x 5 2 * Yf x 3 1 - Yf x 5 2 + Yf x 3 2) * v0 +
        (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * v1 +
        (-Yf x 5 0 * Yf x 3 1 + Yf x 5 0 + Yf x 5 1 * Yf x 3 0 - Yf x 3 0) * v2) := by
  have ev3 := fac_eval_Yf F 6 3
  have ev5 := fac_eval_Yf F 6 5
  have z2 := F.zero 6 2 (by decide); have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  rw [z2, z3] at ev3; rw [z2, z5] at ev5
  unfold facPhi; rw [z2]
  linear_combination (v0 * Yf x 5 2 - v2 * Yf x 5 0) * ev3 +
    (-v0 * Yf x 3 2 + v2 * Yf x 3 0) * ev5

/-- Positive scales of the facet identities (from `Facts`). -/
theorem scales_pos {s t : ℝ} (H : Facts (Yf x) s t) :
    0 < Yf x 5 2 ∧ 0 < Yf x 4 1 ∧ 0 < Yf x 3 0 ∧
      0 < Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2 ∧
      0 < Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0 ∧
      0 < Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0 := by
  have a1 := H.a1; have f1 := H.f1; have e1 := H.e1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at a1 f1 e1
  refine ⟨H.p52, H.p41, H.p30, by linarith, by linarith, by linarith⟩

/-! ### 2. The wall-126 view and its depths -/

/-- `β = G22 - G12`. -/
noncomputable def be12 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 1 2
/-- `γ = G11 - G12`. -/
noncomputable def ga12 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 1 2
/-- `g0 = -(G22 - G12) G01 - (G11 - G12) G02`. -/
noncomputable def g0 (x : Fin 7 → ℝ³) : ℝ := -be12 x * Gm x 0 1 - ga12 x * Gm x 0 2

/-! ### 3. The closer -/

/-! ### 4. Generic frame view, rotation, and the walls 012 / 016 -/

/-- The frame vector `v0 (x0 - x1) + v1 (x2 - x1) + v2 (x6 - x1)`. -/
noncomputable def frameVec (x : Fin 7 → ℝ³) (v0 v1 v2 : ℝ) : ℝ³ :=
  v0 • (x 0 - x 1) + v1 • (x 2 - x 1) + v2 • (x 6 - x 1)

/-! #### Wall 012: `AltA01t` (rim `0 2 3 6 4`) -/

noncomputable def be01 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1
noncomputable def ga01 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 1
/-- `D01 = G00 G11 - G01²`. -/
noncomputable def D01 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2
/-- `g2w = -(G11 - G01) G02 - (G00 - G01) G12`. -/
noncomputable def g2w (x : Fin 7 → ℝ³) : ℝ := -be01 x * Gm x 0 2 - ga01 x * Gm x 1 2

/-! #### Wall 016: `AltA02t` (rim `0 5 2 3 6`) -/

noncomputable def be02 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 0 2
noncomputable def ga02 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 2
/-- `g1w = -(G22 - G02) G01 - (G00 - G02) G12`. -/
noncomputable def g1w (x : Fin 7 → ℝ³) : ℝ := -be02 x * Gm x 0 1 - ga02 x * Gm x 1 2

end Minimality.HeadAltitude
