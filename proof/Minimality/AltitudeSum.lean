module

public import Minimality.Type24Kenobi

/-!
# AltitudeSum

Toolbox identity (Carbon A422).  For an affinely independent triangle `A, B, C` in `R^3` let
`mC = footVec A B C` (apex `C`, chord `AB`), `mA = footVec B C A` (apex `A`, chord `BC`),
`mB = footVec C A B` (apex `B`, chord `CA`).  Each `m` points from its apex to the foot on the opposite
side (`footVec A B C = foot - C`).  Then `mC/|mC|^2 + mA/|mA|^2 + mB/|mB|^2 = 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Kenobi

namespace Minimality.AltSum

/-- Non-degeneracy: `B - A`, `C - A` linearly independent. -/
def TriInd (A B C : ℝ³) : Prop :=
  ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0

theorem foot_rel {A B C : ℝ³} (h : A ≠ B) :
    ⟪A - B, footVec A B C⟫ = 0 ∧ ⟪footVec A B C, A - C⟫ = ⟪footVec A B C, footVec A B C⟫ ∧
    ⟪footVec A B C, B - C⟫ = ⟪footVec A B C, footVec A B C⟫ := by
  have hAB : ⟪A - B, A - B⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 h)).ne'
  have key : ⟪A - B, footVec A B C⟫ = 0 := by
    rw [footVec_eq, inner_sub_right, inner_smul_right]
    unfold footLam
    rw [real_inner_comm]; field_simp; ring
  have e1 : A - C = footVec A B C + footLam A B C • (A - B) := by rw [footVec_eq]; module
  have e2 : B - C = footVec A B C + (footLam A B C - 1) • (A - B) := by rw [footVec_eq]; module
  have key' : ⟪footVec A B C, A - B⟫ = 0 := by rw [real_inner_comm]; exact key
  refine ⟨key, ?_, ?_⟩
  · rw [e1, inner_add_right, inner_smul_right, key']; ring
  · rw [e2, inner_add_right, inner_smul_right, key']; ring

theorem TriInd.ne_AB {A B C : ℝ³} (h : TriInd A B C) : A ≠ B := by
  intro e; have := h 1 0 (by rw [e]; simp); exact absurd this.1 one_ne_zero
theorem TriInd.ne_BC {A B C : ℝ³} (h : TriInd A B C) : B ≠ C := by
  intro e; have := h 1 (-1) (by rw [e]; simp); exact absurd this.1 one_ne_zero
theorem TriInd.ne_CA {A B C : ℝ³} (h : TriInd A B C) : C ≠ A := by
  intro e; have := h 0 1 (by rw [e]; simp); exact absurd this.2 one_ne_zero

theorem TriInd.cyc {A B C : ℝ³} (h : TriInd A B C) : TriInd B C A := by
  intro a b e
  have := h (-a - b) a (by linear_combination (norm := module) e)
  constructor <;> linarith [this.1, this.2]

theorem TriInd.cyc2 {A B C : ℝ³} (h : TriInd A B C) : TriInd C A B := h.cyc.cyc

theorem TriInd.footVec_ne {A B C : ℝ³} (h : TriInd A B C) : footVec A B C ≠ 0 := by
  intro e
  rw [footVec_eq] at e
  have := h (footLam A B C) (-1) (by linear_combination (norm := module) e)
  simp at this

/-- **Altitude sum** (vector form).  `mC = footVec A B C`, `mA = footVec B C A`, `mB = footVec C A B`. -/
theorem altitude_sum_vec {A B C : ℝ³} (h : TriInd A B C) :
    (1 / ⟪footVec A B C, footVec A B C⟫) • footVec A B C +
    (1 / ⟪footVec B C A, footVec B C A⟫) • footVec B C A +
    (1 / ⟪footVec C A B, footVec C A B⟫) • footVec C A B = 0 := by
  obtain ⟨c1, c2, c3⟩ := foot_rel (C := C) h.ne_AB
  obtain ⟨a1, a2, a3⟩ := foot_rel (C := A) h.ne_BC
  obtain ⟨b1, b2, b3⟩ := foot_rel (C := B) h.ne_CA
  have nC : ⟪footVec A B C, footVec A B C⟫ ≠ 0 := (real_inner_self_pos.2 h.footVec_ne).ne'
  have nA : ⟪footVec B C A, footVec B C A⟫ ≠ 0 := (real_inner_self_pos.2 h.cyc.footVec_ne).ne'
  have nB : ⟪footVec C A B, footVec C A B⟫ ≠ 0 := (real_inner_self_pos.2 h.cyc2.footVec_ne).ne'
  have hC : footVec A B C = footLam A B C • (B - A) - (C - A) := by rw [footVec_eq]; module
  have hA : footVec B C A = (1 - footLam B C A) • (B - A) + footLam B C A • (C - A) := by rw [footVec_eq]; module
  have hB : footVec C A B = (-1 : ℝ) • (B - A) + (1 - footLam C A B) • (C - A) := by rw [footVec_eq]; module
  set mC := footVec A B C
  set mA := footVec B C A
  set mB := footVec C A B
  set S := (1 / ⟪mC, mC⟫) • mC + (1 / ⟪mA, mA⟫) • mA + (1 / ⟪mB, mB⟫) • mB with hS
  -- S is in the plane
  have hSp : ∃ p q : ℝ, S = p • (B - A) + q • (C - A) := by
    refine ⟨(1 / ⟪mC, mC⟫) * footLam A B C + (1 / ⟪mA, mA⟫) * (1 - footLam B C A) - (1 / ⟪mB, mB⟫),
      -(1 / ⟪mC, mC⟫) + (1 / ⟪mA, mA⟫) * footLam B C A + (1 / ⟪mB, mB⟫) * (1 - footLam C A B), ?_⟩
    rw [hS, hC, hA, hB]; module
  -- inner products with B - A and C - A
  have eBA : B - A = -(A - B) := by abel
  have eCA : C - A = -(A - C) := by abel
  have c1' : ⟪mC, A - B⟫ = 0 := by rw [real_inner_comm]; exact c1
  have u1 : ⟪mC, B - A⟫ = 0 := by rw [eBA, inner_neg_right, c1']; simp
  have v1 : ⟪mC, C - A⟫ = -⟪mC, mC⟫ := by rw [eCA, inner_neg_right, c2]
  have u3 : ⟪mB, B - A⟫ = -⟪mB, mB⟫ := by rw [eBA, inner_neg_right, b3]
  have v3 : ⟪mB, C - A⟫ = 0 := by rw [real_inner_comm]; exact b1
  have su : ⟪S, B - A⟫ = 0 := by
    rw [hS, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      u1, a2, u3]; field_simp; ring
  have sv : ⟪S, C - A⟫ = 0 := by
    rw [hS, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      v1, a3, v3]; field_simp; ring
  obtain ⟨p, q, hpq⟩ := hSp
  have : ⟪S, S⟫ = 0 := by
    have h2 := congrArg (fun v => ⟪S, v⟫) hpq
    simp only [inner_add_right, inner_smul_right, su, sv] at h2
    simpa using h2
  exact inner_self_eq_zero.1 this

/-- **Altitude sum** (inner-product form), for every `w`. -/
theorem altitude_sum {A B C : ℝ³} (h : TriInd A B C) (w : ℝ³) :
    ⟪w, footVec A B C⟫ / ⟪footVec A B C, footVec A B C⟫ +
    ⟪w, footVec B C A⟫ / ⟪footVec B C A, footVec B C A⟫ +
    ⟪w, footVec C A B⟫ / ⟪footVec C A B, footVec C A B⟫ = 0 := by
  have := congrArg (fun v => ⟪w, v⟫) (altitude_sum_vec h)
  simpa [inner_add_right, inner_smul_right, div_eq_inv_mul] using this

/-- (1) The three numbers `<w, m>` are never all positive. -/
theorem not_all_pos {A B C : ℝ³} (h : TriInd A B C) (w : ℝ³) :
    ¬ (0 < ⟪w, footVec A B C⟫ ∧ 0 < ⟪w, footVec B C A⟫ ∧ 0 < ⟪w, footVec C A B⟫) := by
  rintro ⟨h1, h2, h3⟩
  have := altitude_sum h w
  have p1 : 0 < ⟪footVec A B C, footVec A B C⟫ := real_inner_self_pos.2 h.footVec_ne
  have p2 : 0 < ⟪footVec B C A, footVec B C A⟫ := real_inner_self_pos.2 h.cyc.footVec_ne
  have p3 : 0 < ⟪footVec C A B, footVec C A B⟫ := real_inner_self_pos.2 h.cyc2.footVec_ne
  have := div_pos h1 p1; have := div_pos h2 p2; have := div_pos h3 p3
  linarith

/-- (1') ... and never all negative. -/
theorem not_all_neg {A B C : ℝ³} (h : TriInd A B C) (w : ℝ³) :
    ¬ (⟪w, footVec A B C⟫ < 0 ∧ ⟪w, footVec B C A⟫ < 0 ∧ ⟪w, footVec C A B⟫ < 0) := by
  rintro ⟨h1, h2, h3⟩
  apply not_all_pos h (-w)
  simp only [inner_neg_left]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- (2a) Facet normal `F.N t` (any facet `t`) against the three altitude vectors of the triangle
`x a, x b, x c`. -/
theorem altitude_facet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {a b c : Fin 7}
    (h : TriInd (x a) (x b) (x c)) :
    ¬ (0 < ⟪F.N t, footVec (x a) (x b) (x c)⟫ ∧ 0 < ⟪F.N t, footVec (x b) (x c) (x a)⟫ ∧
       0 < ⟪F.N t, footVec (x c) (x a) (x b)⟫) ∧
    ¬ (⟪F.N t, footVec (x a) (x b) (x c)⟫ < 0 ∧ ⟪F.N t, footVec (x b) (x c) (x a)⟫ < 0 ∧
       ⟪F.N t, footVec (x c) (x a) (x b)⟫ < 0) :=
  ⟨not_all_pos h _, not_all_neg h _⟩

/-- (2b) Height differences `w = x i - x j`. -/
theorem altitude_height {x : Fin 7 → ℝ³} (i j : Fin 7) {a b c : Fin 7}
    (h : TriInd (x a) (x b) (x c)) :
    ¬ (0 < ⟪x i - x j, footVec (x a) (x b) (x c)⟫ ∧ 0 < ⟪x i - x j, footVec (x b) (x c) (x a)⟫ ∧
       0 < ⟪x i - x j, footVec (x c) (x a) (x b)⟫) ∧
    ¬ (⟪x i - x j, footVec (x a) (x b) (x c)⟫ < 0 ∧ ⟪x i - x j, footVec (x b) (x c) (x a)⟫ < 0 ∧
       ⟪x i - x j, footVec (x c) (x a) (x b)⟫ < 0) :=
  ⟨not_all_pos h _, not_all_neg h _⟩

/-- Instance: `A = 0, B = e1, C = e2` is non-degenerate. -/
example : TriInd (0 : ℝ³) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  intro a b e
  have h0 := congrFun (congrArg (fun v : ℝ³ => (v : Fin 3 → ℝ)) e) 0
  have h1 := congrFun (congrArg (fun v : ℝ³ => (v : Fin 3 → ℝ)) e) 1
  simp at h0 h1
  exact ⟨h0, h1⟩

end Minimality.AltSum
