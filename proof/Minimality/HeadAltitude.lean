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

/-- Mirror form: `z4 < z3 < z2`, `z0 < z3`, `z0 < z1 ∨ z0 < z4` (reflection `i ↦ -i`). -/
theorem robUniLex5' (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h43 : LexLt3 (z 4) (z 3)) (h32 : LexLt3 (z 3) (z 2)) (h03 : LexLt3 (z 0) (z 3))
    (h0 : LexLt3 (z 0) (z 1) ∨ LexLt3 (z 0) (z 4)) : RobUniLex z := by
  intro B b c d hb hbc hcd hd
  simp only [lexLt3_iff_key] at h43 h32 h03 h0 ⊢
  -- reflected cycle `k i = lexKey3 (z (-i))`
  have e1 : -(1 : ZMod 5) = 4 := by decide
  have e2 : -(2 : ZMod 5) = 3 := by decide
  have e3 : -(3 : ZMod 5) = 2 := by decide
  have e4 : -(4 : ZMod 5) = 1 := by decide
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
  have H := noAlt5 (fun i => lexKey3 (z (-i))) (by simpa [e1, e2] using h43) (by simpa [e2, e3] using h32)
    (by simpa [e2] using h03) (by simpa [e1, e4, or_comm] using h0)
    (-(B + c)) (c - b) c (c + 5 - d) (by omega) (by omega) (by omega) (by omega)
  have q0 : -(-(B + (c : ZMod 5))) = B + c := neg_neg _
  have q1 : -(-(B + (c : ZMod 5)) + ((c - b : ℕ) : ZMod 5)) = B + b := by
    rw [Nat.cast_sub hbc.le]; ring
  have q2 : -(-(B + (c : ZMod 5)) + ((c : ℕ) : ZMod 5)) = B := by ring
  have q3 : -(-(B + (c : ZMod 5)) + ((c + 5 - d : ℕ) : ZMod 5)) = B + d := by
    rw [Nat.cast_sub (by omega : d ≤ c + 5), Nat.cast_add, h5]; ring
  simp only [q0, q1, q2, q3] at H
  rcases H with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-! ### 1. Facet functionals in frame coordinates (`v = (v0, v1, v2)` along `x0-x1, x2-x1, x6-x1`) -/

/-- The facet value of `F.N t` along the frame vector `v`. -/
noncomputable def facPhi (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) : ℝ :=
  v0 * (F.f t (x 0) - F.f t (x 1)) + v1 * (F.f t (x 2) - F.f t (x 1)) +
    v2 * (F.f t (x 6) - F.f t (x 1))

theorem inner_N_frame (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) :
    ⟪F.N t, v0 • (x 0 - x 1) + v1 • (x 2 - x 1) + v2 • (x 6 - x 1)⟫ = facPhi F t v0 v1 v2 := by
  simp only [inner_add_right, inner_smul_right, F.inner_sub, facPhi]

theorem facPhi2 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    Yf x 5 2 * facPhi F 2 v0 v1 v2 = (-F.f 2 (x 1)) *
      (Yf x 5 2 * v0 + Yf x 5 2 * v1 + (1 - Yf x 5 0 - Yf x 5 1) * v2) := by
  have ev := fac_eval_Yf F 2 5
  have z0 := F.zero 2 0 (by decide); have z2 := F.zero 2 2 (by decide)
  have z5 := F.zero 2 5 (by decide)
  rw [z0, z2, z5] at ev
  unfold facPhi; rw [z0, z2]
  linear_combination (-v2) * ev

theorem facPhi4 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    Yf x 4 1 * facPhi F 4 v0 v1 v2 = (-F.f 4 (x 1)) *
      (Yf x 4 1 * v0 + (1 - Yf x 4 0 - Yf x 4 2) * v1 + Yf x 4 1 * v2) := by
  have ev := fac_eval_Yf F 4 4
  have z0 := F.zero 4 0 (by decide); have z4 := F.zero 4 4 (by decide)
  have z6 := F.zero 4 6 (by decide)
  rw [z0, z4, z6] at ev
  unfold facPhi; rw [z0, z6]
  linear_combination (-v1) * ev

theorem facPhi7 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    Yf x 3 0 * facPhi F 7 v0 v1 v2 = (-F.f 7 (x 1)) *
      ((1 - Yf x 3 1 - Yf x 3 2) * v0 + Yf x 3 0 * v1 + Yf x 3 0 * v2) := by
  have ev := fac_eval_Yf F 7 3
  have z2 := F.zero 7 2 (by decide); have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  rw [z2, z3, z6] at ev
  unfold facPhi; rw [z2, z6]
  linear_combination (-v0) * ev

theorem facPhi3 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) * facPhi F 3 v0 v1 v2 = (-F.f 3 (x 1)) *
      ((Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) * v0 +
        (Yf x 4 0 * Yf x 5 2 - Yf x 4 2 * Yf x 5 0 + Yf x 4 2 - Yf x 5 2) * v1 +
        (Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 + Yf x 5 1 - Yf x 4 1) * v2) := by
  have ev4 := fac_eval_Yf F 3 4
  have ev5 := fac_eval_Yf F 3 5
  have z0 := F.zero 3 0 (by decide); have z4 := F.zero 3 4 (by decide)
  have z5 := F.zero 3 5 (by decide)
  rw [z0, z4] at ev4; rw [z0, z5] at ev5
  unfold facPhi; rw [z0]
  linear_combination (v1 * Yf x 5 2 - v2 * Yf x 5 1) * ev4 +
    (-v1 * Yf x 4 2 + v2 * Yf x 4 1) * ev5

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

theorem facPhi8 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * facPhi F 8 v0 v1 v2 = (-F.f 8 (x 1)) *
      ((Yf x 4 1 * Yf x 3 2 - Yf x 4 1 - Yf x 4 2 * Yf x 3 1 + Yf x 3 1) * v0 +
        (-Yf x 4 0 * Yf x 3 2 + Yf x 4 0 + Yf x 4 2 * Yf x 3 0 - Yf x 3 0) * v1 +
        (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * v2) := by
  have ev3 := fac_eval_Yf F 8 3
  have ev4 := fac_eval_Yf F 8 4
  have z3 := F.zero 8 3 (by decide); have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  rw [z3, z6] at ev3; rw [z4, z6] at ev4
  unfold facPhi; rw [z6]
  linear_combination (v0 * Yf x 4 1 - v1 * Yf x 4 0) * ev3 +
    (-v0 * Yf x 3 1 + v1 * Yf x 3 0) * ev4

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

theorem pos_of_scale {A sc l w : ℝ} (hsc : 0 < sc) (hl : 0 < l) (h : sc * A = l * w)
    (hw : 0 < w) : 0 < A := by
  have : 0 < sc * A := h ▸ mul_pos hl hw
  exact pos_of_mul_pos_right this hsc.le

theorem neg_of_scale {A sc l w : ℝ} (hsc : 0 < sc) (hl : 0 < l) (h : sc * A = l * w)
    (hw : w < 0) : A < 0 := by
  have : sc * A < 0 := h ▸ mul_neg_of_pos_of_neg hl hw
  by_contra hA; push Not at hA; nlinarith

/-! ### 2. The wall-126 view and its depths -/

/-- `β = G22 - G12`. -/
noncomputable def be12 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 1 2
/-- `γ = G11 - G12`. -/
noncomputable def ga12 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 1 2
/-- `D12 = G11 G22 - G12²`. -/
noncomputable def D12 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2
/-- `g0 = -(G22 - G12) G01 - (G11 - G12) G02`. -/
noncomputable def g0 (x : Fin 7 → ℝ³) : ℝ := -be12 x * Gm x 0 1 - ga12 x * Gm x 0 2

/-- The altitude view `B = β (x2 - x1) + γ (x6 - x1)` (= `-u*` of REPORT601). -/
noncomputable def bA12 (x : Fin 7 → ℝ³) : ℝ³ := be12 x • (x 2 - x 1) + ga12 x • (x 6 - x 1)

theorem inner_frame3 (e0 e1 e2 : ℝ³) (y0 y1 y2 β γ : ℝ) :
    ⟪y0 • e0 + y1 • e1 + y2 • e2, β • e1 + γ • e2⟫ =
      y0 * (β * ⟪e0, e1⟫ + γ * ⟪e0, e2⟫) + y1 * (β * ⟪e1, e1⟫ + γ * ⟪e1, e2⟫) +
        y2 * (β * ⟪e1, e2⟫ + γ * ⟪e2, e2⟫) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm e1 e2]
  ring

theorem frame_dec (F : S0xFac 9 s0x_S24 x) (j : Fin 7) :
    x j - x 1 = Yf x j 0 • (x 0 - x 1) + Yf x j 1 • (x 2 - x 1) + Yf x j 2 • (x 6 - x 1) := by
  rw [← emb_frameE_eq, frame_eq x 1 0 2 6 (frameE_det_ne_of_fac F) j, add_sub_cancel_left]

/-- Depth of a frame point at `B` (relative to `x1`). -/
theorem depth_bA12 (F : S0xFac 9 s0x_S24 x) (j : Fin 7) :
    ⟪x j - x 1, bA12 x⟫ = -g0 x * Yf x j 0 + D12 x * (Yf x j 1 + Yf x j 2) := by
  rw [frame_dec F j, bA12, inner_frame3]
  simp only [g0, D12, be12, ga12, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem depth0 : ⟪x 0 - x 1, bA12 x⟫ = -g0 x := by
  rw [bA12, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [g0, be12, ga12, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem depth2 : ⟪x 2 - x 1, bA12 x⟫ = D12 x := by
  rw [bA12, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [D12, be12, ga12, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [real_inner_self_eq_norm_sq]
  ring

theorem depth6 : ⟪x 6 - x 1, bA12 x⟫ = D12 x := by
  rw [bA12, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [D12, be12, ga12, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  ring

theorem diff_inner (i j : Fin 7) (v : ℝ³) :
    ⟪x j - x i, v⟫ = ⟪x j - x 1, v⟫ - ⟪x i - x 1, v⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-- `β + γ = ‖x2 - x6‖² > 0`. -/
theorem be_ga_eq : be12 x + ga12 x = ⟪x 2 - x 6, x 2 - x 6⟫ := by
  have h : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have hk : ∀ e1 e2 : ℝ³, ⟪e1 - e2, e1 - e2⟫ = ⟪e1, e1⟫ + ⟪e2, e2⟫ - 2 * ⟪e1, e2⟫ := by
    intro e1 e2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm e1 e2]; ring
  rw [h, hk]
  simp only [be12, ga12, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### 3. The closer -/

/-- Lex triple of a point at `(B, d1, d2)`. -/
noncomputable def trip (B d1 d2 : ℝ³) (y : ℝ³) : ℝ × ℝ × ℝ := (⟪y, B⟫, ⟪y, d1⟫, ⟪y, d2⟫)

theorem lexLt_of_lvl0 {B d1 d2 : ℝ³} {i j : Fin 7} (h : 0 < ⟪x j - x i, B⟫) :
    LexLt3 (trip B d1 d2 (x i)) (trip B d1 d2 (x j)) := by
  left; simp only [trip]; rw [← inner_sub_left]; exact h

theorem lexLt_of_lvl1 {B d1 d2 : ℝ³} {i j : Fin 7} (h0 : ⟪x j - x i, B⟫ = 0)
    (h : 0 < ⟪x j - x i, d1⟫) :
    LexLt3 (trip B d1 d2 (x i)) (trip B d1 d2 (x j)) := by
  right; simp only [trip]; rw [← inner_sub_left, ← inner_sub_left]; exact ⟨h0, Or.inl h⟩

/-- **AltA12t** (REPORT601): the head altitude closer on the facet-126 wall.  Cell `c04625`
(`U = {3,6,7,8}`, `Dn = {2,4,5}` at `B = -u*`) with strict literals for facets 2, 3, 4, 6, 8
(7 and 5 are automatic), `x0` strictly below the tie `x2 = x6` (`0 < g0 + D12`), and the two
RobUni literals: not both `x4, x5` at or above the tie, not both at or below `x0`. -/
theorem isRupert_of_altA12t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (c2 : Yf x 5 2 * be12 x + (1 - Yf x 5 0 - Yf x 5 1) * ga12 x < 0)
    (c4 : (1 - Yf x 4 0 - Yf x 4 2) * be12 x + Yf x 4 1 * ga12 x < 0)
    (c3 : 0 < (Yf x 4 0 * Yf x 5 2 - Yf x 4 2 * Yf x 5 0 + Yf x 4 2 - Yf x 5 2) * be12 x +
      (Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 + Yf x 5 1 - Yf x 4 1) * ga12 x)
    (c6 : 0 < (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * be12 x +
      (-Yf x 5 0 * Yf x 3 1 + Yf x 5 0 + Yf x 5 1 * Yf x 3 0 - Yf x 3 0) * ga12 x)
    (c8 : 0 < (-Yf x 4 0 * Yf x 3 2 + Yf x 4 0 + Yf x 4 2 * Yf x 3 0 - Yf x 3 0) * be12 x +
      (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * ga12 x)
    (hVT : 0 < g0 x + D12 x)
    (hT : (Yf x 4 1 + Yf x 4 2 - 1) * D12 x < Yf x 4 0 * g0 x ∨
      (Yf x 5 1 + Yf x 5 2 - 1) * D12 x < Yf x 5 0 * g0 x)
    (hV : (Yf x 4 0 - 1) * g0 x < (Yf x 4 1 + Yf x 4 2) * D12 x ∨
      (Yf x 5 0 - 1) * g0 x < (Yf x 5 1 + Yf x 5 2) * D12 x) :
    IsRupert (univ.image x) := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  obtain ⟨s2, s4, s7, s3, s6, s8⟩ := scales_pos H
  have hx := inj_of_fac24 F
  have hB : bA12 x = (0 : ℝ) • (x 0 - x 1) + be12 x • (x 2 - x 1) + ga12 x • (x 6 - x 1) := by
    rw [bA12, zero_smul, zero_add]
  have n26 : x 2 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hx h) (by decide))
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 n26
  have hbg : 0 < be12 x + ga12 x := by rw [be_ga_eq]; exact hpos
  -- facet signs at `B`
  have f2 : ⟪F.N 2, bA12 x⟫ < 0 := by
    rw [hB, inner_N_frame]
    exact neg_of_scale s2 (by linarith [F.neg 2 1 (by decide)]) (facPhi2 F 0 _ _) (by linarith)
  have f4 : ⟪F.N 4, bA12 x⟫ < 0 := by
    rw [hB, inner_N_frame]
    exact neg_of_scale s4 (by linarith [F.neg 4 1 (by decide)]) (facPhi4 F 0 _ _) (by linarith)
  have f7 : 0 < ⟪F.N 7, bA12 x⟫ := by
    rw [hB, inner_N_frame]
    exact pos_of_scale s7 (by linarith [F.neg 7 1 (by decide)]) (facPhi7 F 0 _ _)
      (by nlinarith [mul_pos s7 hbg])
  have f3 : 0 < ⟪F.N 3, bA12 x⟫ := by
    rw [hB, inner_N_frame]
    exact pos_of_scale s3 (by linarith [F.neg 3 1 (by decide)]) (facPhi3 F 0 _ _) (by linarith)
  have f6 : 0 < ⟪F.N 6, bA12 x⟫ := by
    rw [hB, inner_N_frame]
    exact pos_of_scale s6 (by linarith [F.neg 6 1 (by decide)]) (facPhi6 F 0 _ _) (by linarith)
  have f8 : 0 < ⟪F.N 8, bA12 x⟫ := by
    rw [hB, inner_N_frame]
    exact pos_of_scale s8 (by linarith [F.neg 8 1 (by decide)]) (facPhi8 F 0 _ _) (by linarith)
  have f5 : ⟪F.N 5, bA12 x⟫ = 0 := by
    rw [bA12, inner_add_right, inner_smul_right, inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    ring
  have f5d : ⟪F.N 5, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have f5e : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  -- depths
  have d4 := depth_bA12 F 4
  have d5 := depth_bA12 F 5
  have d0 : ⟪x 0 - x 1, bA12 x⟫ = -g0 x := depth0
  have d2 : ⟪x 2 - x 1, bA12 x⟫ = D12 x := depth2
  have d6 : ⟪x 6 - x 1, bA12 x⟫ = D12 x := depth6
  have t26 : ⟪x 2 - x 6, bA12 x⟫ = 0 := by rw [diff_inner 6 2, d2, d6]; ring
  have l06 : 0 < ⟪x 6 - x 0, bA12 x⟫ := by rw [diff_inner 0 6, d6, d0]; linarith
  have l02 : 0 < ⟪x 2 - x 0, bA12 x⟫ := by rw [diff_inner 0 2, d2, d0]; linarith
  have l0 : 0 < ⟪x 4 - x 0, bA12 x⟫ ∨ 0 < ⟪x 5 - x 0, bA12 x⟫ := by
    rw [diff_inner 0 4, diff_inner 0 5, d4, d5, d0]
    rcases hV with h | h
    · left; linarith
    · right; linarith
  rcases hT with hX | hY
  · -- `x4` strictly below the tie: tilt `x2 - x6` (x6 below x2)
    have l46 : 0 < ⟪x 6 - x 4, bA12 x⟫ := by rw [diff_inner 4 6, d6, d4]; linarith
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cW04625 cyc_A (bA12 x) (x 2 - x 6)
      (x 0 - x 1) ?_ ?_ ?_
    · intro t ht
      simp only [U_A, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl f3
      · exact Or.inl f6
      · exact Or.inl f7
      · exact Or.inl f8
    · intro t ht
      simp only [Dn_A, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [f5]; simp, Or.inr ⟨by rw [f5d]; simp, by linarith⟩⟩
    · have e : ∀ i : ZMod 5, (⟪x (cW04625 i), bA12 x⟫, ⟪x (cW04625 i), x 2 - x 6⟫,
          ⟪x (cW04625 i), x 0 - x 1⟫) = trip (bA12 x) (x 2 - x 6) (x 0 - x 1) (x (cW04625 i)) :=
        fun i => rfl
      simp only [e]
      refine robUniLex5 _ ?_ ?_ ?_ ?_
      · exact lexLt_of_lvl0 (i := 4) (j := 6) l46
      · exact lexLt_of_lvl1 (i := 6) (j := 2) t26 hpos
      · exact lexLt_of_lvl0 (i := 0) (j := 6) l06
      · rcases l0 with h | h
        · exact Or.inl (lexLt_of_lvl0 (i := 0) (j := 4) h)
        · exact Or.inr (lexLt_of_lvl0 (i := 0) (j := 5) h)
  · -- `x5` strictly below the tie: tilt `x6 - x2` (x2 below x6)
    have l52 : 0 < ⟪x 2 - x 5, bA12 x⟫ := by rw [diff_inner 5 2, d2, d5]; linarith
    have t62 : ⟪x 6 - x 2, bA12 x⟫ = 0 := by rw [diff_inner 2 6, d2, d6]; ring
    have hpos' : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := by
      have : x 6 - x 2 = -(x 2 - x 6) := by abel
      rw [this, inner_neg_left, inner_neg_right, neg_neg]; exact hpos
    have f5d' : ⟪F.N 5, x 6 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cW04625 cyc_A (bA12 x) (x 6 - x 2)
      (x 0 - x 1) ?_ ?_ ?_
    · intro t ht
      simp only [U_A, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inl f3
      · exact Or.inl f6
      · exact Or.inl f7
      · exact Or.inl f8
    · intro t ht
      simp only [Dn_A, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [f5]; simp, Or.inr ⟨by rw [f5d']; simp, by linarith⟩⟩
    · have e : ∀ i : ZMod 5, (⟪x (cW04625 i), bA12 x⟫, ⟪x (cW04625 i), x 6 - x 2⟫,
          ⟪x (cW04625 i), x 0 - x 1⟫) = trip (bA12 x) (x 6 - x 2) (x 0 - x 1) (x (cW04625 i)) :=
        fun i => rfl
      simp only [e]
      refine robUniLex5' _ ?_ ?_ ?_ ?_
      · exact lexLt_of_lvl0 (i := 5) (j := 2) l52
      · exact lexLt_of_lvl1 (i := 2) (j := 6) t62 hpos'
      · exact lexLt_of_lvl0 (i := 0) (j := 2) l02
      · rcases l0 with h | h
        · exact Or.inl (lexLt_of_lvl0 (i := 0) (j := 4) h)
        · exact Or.inr (lexLt_of_lvl0 (i := 0) (j := 5) h)

/-! ### 4. Generic frame view, rotation, and the walls 012 / 016 -/

/-- Robust unimodality is invariant under rotation of the cycle. -/
theorem robUniLex_rot {k : ℕ} (z : ZMod k → ℝ × ℝ × ℝ) (r : ZMod k)
    (h : RobUniLex (fun i => z (i + r))) : RobUniLex z := by
  intro B b c d hb hbc hcd hd
  have H := h (B - r) b c d hb hbc hcd hd
  have e : ∀ n : ZMod k, B - r + n + r = B + n := fun n => by ring
  simp only [e, sub_add_cancel] at H
  exact H

/-- The frame vector `v0 (x0 - x1) + v1 (x2 - x1) + v2 (x6 - x1)`. -/
noncomputable def frameVec (x : Fin 7 → ℝ³) (v0 v1 v2 : ℝ) : ℝ³ :=
  v0 • (x 0 - x 1) + v1 • (x 2 - x 1) + v2 • (x 6 - x 1)

theorem inner_frame_gen (e0 e1 e2 : ℝ³) (y0 y1 y2 v0 v1 v2 : ℝ) :
    ⟪y0 • e0 + y1 • e1 + y2 • e2, v0 • e0 + v1 • e1 + v2 • e2⟫ =
      y0 * (v0 * ⟪e0, e0⟫ + v1 * ⟪e0, e1⟫ + v2 * ⟪e0, e2⟫) +
      y1 * (v0 * ⟪e0, e1⟫ + v1 * ⟪e1, e1⟫ + v2 * ⟪e1, e2⟫) +
      y2 * (v0 * ⟪e0, e2⟫ + v1 * ⟪e1, e2⟫ + v2 * ⟪e2, e2⟫) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
  ring

theorem depth_vw (F : S0xFac 9 s0x_S24 x) (j : Fin 7) (v0 v1 v2 : ℝ) :
    ⟪x j - x 1, frameVec x v0 v1 v2⟫ =
      Yf x j 0 * (v0 * Gm x 0 0 + v1 * Gm x 0 1 + v2 * Gm x 0 2) +
      Yf x j 1 * (v0 * Gm x 0 1 + v1 * Gm x 1 1 + v2 * Gm x 1 2) +
      Yf x j 2 * (v0 * Gm x 0 2 + v1 * Gm x 1 2 + v2 * Gm x 2 2) := by
  rw [frame_dec F j, frameVec, inner_frame_gen]
  simp only [Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem depth_vw0 (v0 v1 v2 : ℝ) :
    ⟪x 0 - x 1, frameVec x v0 v1 v2⟫ = v0 * Gm x 0 0 + v1 * Gm x 0 1 + v2 * Gm x 0 2 := by
  simp only [frameVec, inner_add_right, real_inner_smul_right, Gm, CoverOB1.frameGram, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

theorem depth_vw2 (v0 v1 v2 : ℝ) :
    ⟪x 2 - x 1, frameVec x v0 v1 v2⟫ = v0 * Gm x 0 1 + v1 * Gm x 1 1 + v2 * Gm x 1 2 := by
  simp only [frameVec, inner_add_right, real_inner_smul_right, Gm, CoverOB1.frameGram, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)]

theorem depth_vw6 (v0 v1 v2 : ℝ) :
    ⟪x 6 - x 1, frameVec x v0 v1 v2⟫ = v0 * Gm x 0 2 + v1 * Gm x 1 2 + v2 * Gm x 2 2 := by
  simp only [frameVec, inner_add_right, real_inner_smul_right, Gm, CoverOB1.frameGram, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]

theorem norm_sub_frame (i j : Fin 7) :
    ⟪x i - x j, x i - x j⟫ =
      ⟪x i - x 1, x i - x 1⟫ + ⟪x j - x 1, x j - x 1⟫ - 2 * ⟪x i - x 1, x j - x 1⟫ := by
  have h : x i - x j = (x i - x 1) - (x j - x 1) := by abel
  have hk : ∀ e1 e2 : ℝ³, ⟪e1 - e2, e1 - e2⟫ = ⟪e1, e1⟫ + ⟪e2, e2⟫ - 2 * ⟪e1, e2⟫ := by
    intro e1 e2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm e1 e2]; ring
  rw [h, hk]

/-! #### Wall 012: `AltA01t` (rim `0 2 3 6 4`) -/

noncomputable def be01 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1
noncomputable def ga01 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 1
/-- `D01 = G00 G11 - G01²`. -/
noncomputable def D01 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2
/-- `g2w = -(G11 - G01) G02 - (G00 - G01) G12`. -/
noncomputable def g2w (x : Fin 7 → ℝ³) : ℝ := -be01 x * Gm x 0 2 - ga01 x * Gm x 1 2

def cA01 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
def U01 : Finset (Fin 9) := {2, 3, 6, 8}
def Dn01 : Finset (Fin 9) := {0, 4, 7}
theorem cyc01 : S0xCycUD s0x_S24 cA01 U01 Dn01 := by decide
theorem inj_cA01 : Function.Injective cA01 := by
  intro a b h; revert a b h; decide

/-- **AltA01t** (REPORT601): altitude closer on the facet-012 wall, view
`B = (G11 - G01)(x0 - x1) + (G00 - G01)(x2 - x1)` (`= -u*`), cell `U = {2,3,6,8}`,
`Dn = {0,4,7}` (2 automatic, 0 decided by `x6 - x1`), tie `x0 = x2` on top, valley `x6`. -/
theorem isRupert_of_altA01t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (c3 : 0 < (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) * be01 x +
      (Yf x 4 0 * Yf x 5 2 - Yf x 4 2 * Yf x 5 0 + Yf x 4 2 - Yf x 5 2) * ga01 x)
    (c6 : 0 < (-Yf x 5 1 * Yf x 3 2 + Yf x 5 2 * Yf x 3 1 - Yf x 5 2 + Yf x 3 2) * be01 x +
      (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * ga01 x)
    (c8 : 0 < (Yf x 4 1 * Yf x 3 2 - Yf x 4 1 - Yf x 4 2 * Yf x 3 1 + Yf x 3 1) * be01 x +
      (-Yf x 4 0 * Yf x 3 2 + Yf x 4 0 + Yf x 4 2 * Yf x 3 0 - Yf x 3 0) * ga01 x)
    (c4 : Yf x 4 1 * be01 x + (1 - Yf x 4 0 - Yf x 4 2) * ga01 x < 0)
    (c7 : (1 - Yf x 3 1 - Yf x 3 2) * be01 x + Yf x 3 0 * ga01 x < 0)
    (hVT : 0 < g2w x + D01 x)
    (hT : (Yf x 4 0 + Yf x 4 1 - 1) * D01 x < Yf x 4 2 * g2w x ∨
      (Yf x 3 0 + Yf x 3 1 - 1) * D01 x < Yf x 3 2 * g2w x)
    (hV : (Yf x 4 2 - 1) * g2w x < (Yf x 4 0 + Yf x 4 1) * D01 x ∨
      (Yf x 3 2 - 1) * g2w x < (Yf x 3 0 + Yf x 3 1) * D01 x) :
    IsRupert (univ.image x) := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  obtain ⟨s2, s4, s7, s3, s6, s8⟩ := scales_pos H
  have hx := inj_of_fac24 F
  set B := frameVec x (be01 x) (ga01 x) 0 with hBdef
  have n02 : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hx h) (by decide))
  have hpos : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := real_inner_self_pos.2 n02
  have hbg : 0 < be01 x + ga01 x := by
    have h1 := norm_sub_frame (x := x) 0 2
    have e : be01 x + ga01 x = ⟪x 0 - x 1, x 0 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ -
        2 * ⟪x 0 - x 1, x 2 - x 1⟫ := by
      simp only [be01, ga01, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [e, ← h1]; exact hpos
  have f2 : 0 < ⟪F.N 2, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s2 (by linarith [F.neg 2 1 (by decide)]) (facPhi2 F _ _ 0)
      (by nlinarith [mul_pos s2 hbg])
  have f3 : 0 < ⟪F.N 3, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s3 (by linarith [F.neg 3 1 (by decide)]) (facPhi3 F _ _ 0) (by linarith)
  have f6 : 0 < ⟪F.N 6, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s6 (by linarith [F.neg 6 1 (by decide)]) (facPhi6 F _ _ 0) (by linarith)
  have f8 : 0 < ⟪F.N 8, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s8 (by linarith [F.neg 8 1 (by decide)]) (facPhi8 F _ _ 0) (by linarith)
  have f4 : ⟪F.N 4, B⟫ < 0 := by
    rw [hBdef, frameVec, inner_N_frame]
    exact neg_of_scale s4 (by linarith [F.neg 4 1 (by decide)]) (facPhi4 F _ _ 0) (by linarith)
  have f7 : ⟪F.N 7, B⟫ < 0 := by
    rw [hBdef, frameVec, inner_N_frame]
    exact neg_of_scale s7 (by linarith [F.neg 7 1 (by decide)]) (facPhi7 F _ _ 0) (by linarith)
  have f0 : ⟪F.N 0, B⟫ = 0 := by
    rw [hBdef, frameVec, inner_N_frame, facPhi, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.zero 0 2 (by decide)]; ring
  have f0d : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have f0d' : ⟪F.N 0, x 0 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have f0e : ⟪F.N 0, x 6 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  -- depths: `w_j = D01 (Y_j0 + Y_j1) - g2w Y_j2`
  have d3 : ⟪x 3 - x 1, B⟫ = D01 x * (Yf x 3 0 + Yf x 3 1) - g2w x * Yf x 3 2 := by
    rw [hBdef, depth_vw F]; simp only [D01, g2w, be01, ga01]; ring
  have d4 : ⟪x 4 - x 1, B⟫ = D01 x * (Yf x 4 0 + Yf x 4 1) - g2w x * Yf x 4 2 := by
    rw [hBdef, depth_vw F]; simp only [D01, g2w, be01, ga01]; ring
  have d0 : ⟪x 0 - x 1, B⟫ = D01 x := by
    rw [hBdef, depth_vw0]; simp only [D01, be01, ga01]; ring
  have d2 : ⟪x 2 - x 1, B⟫ = D01 x := by
    rw [hBdef, depth_vw2]; simp only [D01, be01, ga01]; ring
  have d6 : ⟪x 6 - x 1, B⟫ = -g2w x := by
    rw [hBdef, depth_vw6]; simp only [g2w, be01, ga01]; ring
  have l60 : 0 < ⟪x 0 - x 6, B⟫ := by rw [diff_inner 6 0, d0, d6]; linarith
  have l62 : 0 < ⟪x 2 - x 6, B⟫ := by rw [diff_inner 6 2, d2, d6]; linarith
  have l6 : 0 < ⟪x 4 - x 6, B⟫ ∨ 0 < ⟪x 3 - x 6, B⟫ := by
    rw [diff_inner 6 4, diff_inner 6 3, d4, d3, d6]
    rcases hV with h | h
    · left; linarith
    · right; linarith
  have hU : ∀ t ∈ U01, LexPos3 ⟪F.N t, B⟫ ⟪F.N t, x 2 - x 0⟫ ⟪F.N t, x 6 - x 1⟫ ∧
      LexPos3 ⟪F.N t, B⟫ ⟪F.N t, x 0 - x 2⟫ ⟪F.N t, x 6 - x 1⟫ := by
    intro t ht
    simp only [U01, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl f2, Or.inl f2⟩
    · exact ⟨Or.inl f3, Or.inl f3⟩
    · exact ⟨Or.inl f6, Or.inl f6⟩
    · exact ⟨Or.inl f8, Or.inl f8⟩
  have hD : ∀ t ∈ Dn01, LexPos3 (-⟪F.N t, B⟫) (-⟪F.N t, x 2 - x 0⟫) (-⟪F.N t, x 6 - x 1⟫) ∧
      LexPos3 (-⟪F.N t, B⟫) (-⟪F.N t, x 0 - x 2⟫) (-⟪F.N t, x 6 - x 1⟫) := by
    intro t ht
    simp only [Dn01, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨Or.inr ⟨by rw [f0]; simp, Or.inr ⟨by rw [f0d]; simp, by linarith⟩⟩,
        Or.inr ⟨by rw [f0]; simp, Or.inr ⟨by rw [f0d']; simp, by linarith⟩⟩⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  rcases hT with hX | hY
  · -- `x4` below the tie: tilt `x2 - x0` (`x0` below `x2`); rotation by 3 puts `x6` first
    have l40 : 0 < ⟪x 0 - x 4, B⟫ := by rw [diff_inner 4 0, d0, d4]; linarith
    have t02 : ⟪x 2 - x 0, B⟫ = 0 := by rw [diff_inner 0 2, d2, d0]; ring
    have hp : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := by
      have : x 2 - x 0 = -(x 0 - x 2) := by abel
      rw [this, inner_neg_left, inner_neg_right, neg_neg]; exact hpos
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cA01 cyc01 B
      (x 2 - x 0) (x 6 - x 1) (fun t ht => (hU t ht).1) (fun t ht => (hD t ht).1) ?_
    refine robUniLex_rot _ 3 (robUniLex5 _ ?_ ?_ ?_ ?_)
    · exact lexLt_of_lvl0 (i := 4) (j := 0) l40
    · exact lexLt_of_lvl1 (i := 0) (j := 2) t02 hp
    · exact lexLt_of_lvl0 (i := 6) (j := 0) l60
    · rcases l6 with h | h
      · exact Or.inl (lexLt_of_lvl0 (i := 6) (j := 4) h)
      · exact Or.inr (lexLt_of_lvl0 (i := 6) (j := 3) h)
  · -- `x3` below the tie: tilt `x0 - x2` (`x2` below `x0`)
    have l32 : 0 < ⟪x 2 - x 3, B⟫ := by rw [diff_inner 3 2, d2, d3]; linarith
    have t20 : ⟪x 0 - x 2, B⟫ = 0 := by rw [diff_inner 2 0, d2, d0]; ring
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cA01 cyc01 B
      (x 0 - x 2) (x 6 - x 1) (fun t ht => (hU t ht).2) (fun t ht => (hD t ht).2) ?_
    refine robUniLex_rot _ 3 (robUniLex5' _ ?_ ?_ ?_ ?_)
    · exact lexLt_of_lvl0 (i := 3) (j := 2) l32
    · exact lexLt_of_lvl1 (i := 2) (j := 0) t20 hpos
    · exact lexLt_of_lvl0 (i := 6) (j := 2) l62
    · rcases l6 with h | h
      · exact Or.inl (lexLt_of_lvl0 (i := 6) (j := 4) h)
      · exact Or.inr (lexLt_of_lvl0 (i := 6) (j := 3) h)

/-! #### Wall 016: `AltA02t` (rim `0 5 2 3 6`) -/

noncomputable def be02 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 0 2
noncomputable def ga02 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 2
/-- `D02w = G00 G22 - G02²`. -/
noncomputable def D02w (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2
/-- `g1w = -(G22 - G02) G01 - (G00 - G02) G12`. -/
noncomputable def g1w (x : Fin 7 → ℝ³) : ℝ := -be02 x * Gm x 0 1 - ga02 x * Gm x 1 2

def cA02 : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]
def U02 : Finset (Fin 9) := {3, 4, 6, 8}
def Dn02 : Finset (Fin 9) := {1, 2, 7}
theorem cyc02 : S0xCycUD s0x_S24 cA02 U02 Dn02 := by decide
theorem inj_cA02 : Function.Injective cA02 := by
  intro a b h; revert a b h; decide

/-- **AltA02t** (REPORT601): altitude closer on the facet-016 wall, view
`B = (G22 - G02)(x0 - x1) + (G00 - G02)(x6 - x1)` (`= u*`), cell `U = {3,4,6,8}`,
`Dn = {1,2,7}` (4 automatic, 1 decided by `x2 - x1`), tie `x0 = x6` on top, valley `x2`. -/
theorem isRupert_of_altA02t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (c3 : 0 < (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) * be02 x +
      (Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 + Yf x 5 1 - Yf x 4 1) * ga02 x)
    (c6 : 0 < (-Yf x 5 1 * Yf x 3 2 + Yf x 5 2 * Yf x 3 1 - Yf x 5 2 + Yf x 3 2) * be02 x +
      (-Yf x 5 0 * Yf x 3 1 + Yf x 5 0 + Yf x 5 1 * Yf x 3 0 - Yf x 3 0) * ga02 x)
    (c8 : 0 < (Yf x 4 1 * Yf x 3 2 - Yf x 4 1 - Yf x 4 2 * Yf x 3 1 + Yf x 3 1) * be02 x +
      (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * ga02 x)
    (c2 : Yf x 5 2 * be02 x + (1 - Yf x 5 0 - Yf x 5 1) * ga02 x < 0)
    (c7 : (1 - Yf x 3 1 - Yf x 3 2) * be02 x + Yf x 3 0 * ga02 x < 0)
    (hVT : 0 < g1w x + D02w x)
    (hT : (Yf x 3 0 + Yf x 3 2 - 1) * D02w x < Yf x 3 1 * g1w x ∨
      (Yf x 5 0 + Yf x 5 2 - 1) * D02w x < Yf x 5 1 * g1w x)
    (hV : (Yf x 3 1 - 1) * g1w x < (Yf x 3 0 + Yf x 3 2) * D02w x ∨
      (Yf x 5 1 - 1) * g1w x < (Yf x 5 0 + Yf x 5 2) * D02w x) :
    IsRupert (univ.image x) := by
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  obtain ⟨s2, s4, s7, s3, s6, s8⟩ := scales_pos H
  have hx := inj_of_fac24 F
  set B := frameVec x (be02 x) 0 (ga02 x) with hBdef
  have n06 : x 0 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => absurd (hx h) (by decide))
  have hpos : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 n06
  have hbg : 0 < be02 x + ga02 x := by
    have h1 := norm_sub_frame (x := x) 0 6
    have e : be02 x + ga02 x = ⟪x 0 - x 1, x 0 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ -
        2 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
      simp only [be02, ga02, Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [e, ← h1]; exact hpos
  have f4 : 0 < ⟪F.N 4, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s4 (by linarith [F.neg 4 1 (by decide)]) (facPhi4 F _ 0 _)
      (by nlinarith [mul_pos s4 hbg])
  have f3 : 0 < ⟪F.N 3, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s3 (by linarith [F.neg 3 1 (by decide)]) (facPhi3 F _ 0 _) (by linarith)
  have f6 : 0 < ⟪F.N 6, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s6 (by linarith [F.neg 6 1 (by decide)]) (facPhi6 F _ 0 _) (by linarith)
  have f8 : 0 < ⟪F.N 8, B⟫ := by
    rw [hBdef, frameVec, inner_N_frame]
    exact pos_of_scale s8 (by linarith [F.neg 8 1 (by decide)]) (facPhi8 F _ 0 _) (by linarith)
  have f2 : ⟪F.N 2, B⟫ < 0 := by
    rw [hBdef, frameVec, inner_N_frame]
    exact neg_of_scale s2 (by linarith [F.neg 2 1 (by decide)]) (facPhi2 F _ 0 _) (by linarith)
  have f7 : ⟪F.N 7, B⟫ < 0 := by
    rw [hBdef, frameVec, inner_N_frame]
    exact neg_of_scale s7 (by linarith [F.neg 7 1 (by decide)]) (facPhi7 F _ 0 _) (by linarith)
  have f1 : ⟪F.N 1, B⟫ = 0 := by
    rw [hBdef, frameVec, inner_N_frame, facPhi, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.zero 1 6 (by decide)]; ring
  have f1d : ⟪F.N 1, x 0 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
  have f1d' : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
  have f1e : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  -- depths: `w_j = D02w (Y_j0 + Y_j2) - g1w Y_j1`
  have d3 : ⟪x 3 - x 1, B⟫ = D02w x * (Yf x 3 0 + Yf x 3 2) - g1w x * Yf x 3 1 := by
    rw [hBdef, depth_vw F]; simp only [D02w, g1w, be02, ga02]; ring
  have d5 : ⟪x 5 - x 1, B⟫ = D02w x * (Yf x 5 0 + Yf x 5 2) - g1w x * Yf x 5 1 := by
    rw [hBdef, depth_vw F]; simp only [D02w, g1w, be02, ga02]; ring
  have d0 : ⟪x 0 - x 1, B⟫ = D02w x := by
    rw [hBdef, depth_vw0]; simp only [D02w, be02, ga02]; ring
  have d6 : ⟪x 6 - x 1, B⟫ = D02w x := by
    rw [hBdef, depth_vw6]; simp only [D02w, be02, ga02]; ring
  have d2 : ⟪x 2 - x 1, B⟫ = -g1w x := by
    rw [hBdef, depth_vw2]; simp only [g1w, be02, ga02]; ring
  have l26 : 0 < ⟪x 6 - x 2, B⟫ := by rw [diff_inner 2 6, d6, d2]; linarith
  have l20 : 0 < ⟪x 0 - x 2, B⟫ := by rw [diff_inner 2 0, d0, d2]; linarith
  have l2 : 0 < ⟪x 3 - x 2, B⟫ ∨ 0 < ⟪x 5 - x 2, B⟫ := by
    rw [diff_inner 2 3, diff_inner 2 5, d3, d5, d2]
    rcases hV with h | h
    · left; linarith
    · right; linarith
  have hU : ∀ t ∈ U02, LexPos3 ⟪F.N t, B⟫ ⟪F.N t, x 0 - x 6⟫ ⟪F.N t, x 2 - x 1⟫ ∧
      LexPos3 ⟪F.N t, B⟫ ⟪F.N t, x 6 - x 0⟫ ⟪F.N t, x 2 - x 1⟫ := by
    intro t ht
    simp only [U02, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl f3, Or.inl f3⟩
    · exact ⟨Or.inl f4, Or.inl f4⟩
    · exact ⟨Or.inl f6, Or.inl f6⟩
    · exact ⟨Or.inl f8, Or.inl f8⟩
  have hD : ∀ t ∈ Dn02, LexPos3 (-⟪F.N t, B⟫) (-⟪F.N t, x 0 - x 6⟫) (-⟪F.N t, x 2 - x 1⟫) ∧
      LexPos3 (-⟪F.N t, B⟫) (-⟪F.N t, x 6 - x 0⟫) (-⟪F.N t, x 2 - x 1⟫) := by
    intro t ht
    simp only [Dn02, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨Or.inr ⟨by rw [f1]; simp, Or.inr ⟨by rw [f1d]; simp, by linarith⟩⟩,
        Or.inr ⟨by rw [f1]; simp, Or.inr ⟨by rw [f1d']; simp, by linarith⟩⟩⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  rcases hT with hX | hY
  · -- `x3` below the tie: tilt `x0 - x6` (`x6` below `x0`); rotation by 2 puts `x2` first
    have l36 : 0 < ⟪x 6 - x 3, B⟫ := by rw [diff_inner 3 6, d6, d3]; linarith
    have t60 : ⟪x 0 - x 6, B⟫ = 0 := by rw [diff_inner 6 0, d0, d6]; ring
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cA02 cyc02 B
      (x 0 - x 6) (x 2 - x 1) (fun t ht => (hU t ht).1) (fun t ht => (hD t ht).1) ?_
    refine robUniLex_rot _ 2 (robUniLex5 _ ?_ ?_ ?_ ?_)
    · exact lexLt_of_lvl0 (i := 3) (j := 6) l36
    · exact lexLt_of_lvl1 (i := 6) (j := 0) t60 hpos
    · exact lexLt_of_lvl0 (i := 2) (j := 6) l26
    · rcases l2 with h | h
      · exact Or.inl (lexLt_of_lvl0 (i := 2) (j := 3) h)
      · exact Or.inr (lexLt_of_lvl0 (i := 2) (j := 5) h)
  · -- `x5` below the tie: tilt `x6 - x0` (`x0` below `x6`)
    have l50 : 0 < ⟪x 0 - x 5, B⟫ := by rw [diff_inner 5 0, d0, d5]; linarith
    have t06 : ⟪x 6 - x 0, B⟫ = 0 := by rw [diff_inner 0 6, d0, d6]; ring
    have hp : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ := by
      have : x 6 - x 0 = -(x 0 - x 6) := by abel
      rw [this, inner_neg_left, inner_neg_right, neg_neg]; exact hpos
    refine Minimality.LexCell.isRupert_of_lexCell (k := 5) (by norm_num) F hx inj_cA02 cyc02 B
      (x 6 - x 0) (x 2 - x 1) (fun t ht => (hU t ht).2) (fun t ht => (hD t ht).2) ?_
    refine robUniLex_rot _ 2 (robUniLex5' _ ?_ ?_ ?_ ?_)
    · exact lexLt_of_lvl0 (i := 5) (j := 0) l50
    · exact lexLt_of_lvl1 (i := 0) (j := 6) t06 hp
    · exact lexLt_of_lvl0 (i := 2) (j := 0) l20
    · rcases l2 with h | h
      · exact Or.inl (lexLt_of_lvl0 (i := 2) (j := 3) h)
      · exact Or.inr (lexLt_of_lvl0 (i := 2) (j := 5) h)

end Minimality.HeadAltitude
