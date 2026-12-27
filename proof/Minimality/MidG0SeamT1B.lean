module

public import Minimality.MidG0SeamT1
public import Minimality.Type24SAT.K24.ParR2
public import Minimality.Type24SAT.K24.ParBox

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamT1B

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
    Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly
    Minimality.MidG0SeamT1

section
variable {x : Fin 7 → ℝ³}

/-- Orientation signs: with the `orientC` sign `ε`: `D2 > 0`, `D3 < 0`, `Q < 0` (scaled by `ε`). -/
theorem sgn_dets (F : S0xFac 9 s0x_S24 x) : ∃ ε : ℝ,
    0 < ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) ∧
    ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) < 0 ∧
    ε * det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) < 0 := by
  obtain ⟨ε, hε⟩ := orientC F
  have adj := adj24 F 2 3 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ε hε
  have bC := brk_id24 F 2 0 5 2 6 (by decide) (by decide) (by decide)
  have bD := brk_id24 F 3 0 5 4 6 (by decide) (by decide) (by decide)
  have bD2 := brk_id24 F 3 0 5 4 2 (by decide) (by decide) (by decide)
  have fC := off24 F 2 0 6 (by decide) (by decide)
  have fD := off24 F 3 0 6 (by decide) (by decide)
  have fD2 := off24 F 3 0 2 (by decide) (by decide)
  have nC := nn24 F 2
  have nD := nn24 F 3
  have sw1 : det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) = -det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw2 : det3 (x 5 - x 0) (x 4 - x 0) (x 6 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw5 : det3 (x 5 - x 0) (x 4 - x 0) (x 2 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  refine ⟨ε, ?_, ?_, ?_⟩
  · have h1 : 0 < ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ := mul_pos hε fC
    have e : ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ =
        ⟪F.N 2, F.N 2⟫ * (ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) := by
      rw [mul_assoc, bC, sw1]; ring
    rw [e] at h1
    exact pos_of_mul_pos_right h1 nC.le
  · have h1 : 0 < (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ := mul_pos adj fD
    have e : (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ =
        ⟪F.N 3, F.N 3⟫ * (-(ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) := by
      rw [mul_assoc, bD, sw2]; ring
    rw [e] at h1
    have := pos_of_mul_pos_right h1 nD.le
    linarith
  · have h1 : 0 < (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 2⟫ := mul_pos adj fD2
    have e : (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 2⟫ =
        ⟪F.N 3, F.N 3⟫ * (-(ε * det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0))) := by
      rw [mul_assoc, bD2, sw5]; ring
    rw [e] at h1
    have := pos_of_mul_pos_right h1 nD.le
    linarith

/-- Cramer: `-D3 * W = D2 e4 + Q e6 + det[e4,e6,W] e5`, `W = x5 - x2`. -/
private theorem cramer_W (i : Fin 3) :
    (-det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) * (x 5 - x 2) i =
      det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) * (x 4 - x 0) i +
      det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) * (x 6 - x 0) i +
      det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 2) * (x 5 - x 0) i := by
  fin_cases i <;> simp only [det3_expand, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Theorem 1 and the coefficients. -/
theorem t1_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha0 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) :
    ∃ al be : ℝ, 0 < al ∧ be < 0 ∧ 0 < al + be ∧ s < al ∧
      x 3 - x 2 = al • (x 4 - x 0) + be • (x 6 - x 0) ∧
      ⟪x 5 - x 0, x 4 - x 0⟫ = 0 ∧ ⟪x 5 - x 0, x 6 - x 0⟫ = 0 ∧
      ⟪F.N 6, x 4 - x 0⟫ = 0 ∧ ⟪F.N 6, x 6 - x 0⟫ = 0 := by
  subst ht
  obtain ⟨ε, hD2, hD3, hQ⟩ := sgn_dets F
  have g2 := inner_G2 F hx3 hE0
  have sw3 : det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) = -det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hdet : det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 2) = 0 := by
    have : det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 2) =
        det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) - det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [this]; linarith
  set P := ε * (-det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)) with hP
  set α := ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) with hα
  set β := ε * det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) with hβ
  have hPpos : 0 < P := by rw [hP]; linarith
  have hW : P • (x 5 - x 2) = α • (x 4 - x 0) + β • (x 6 - x 0) := by
    ext i
    have := cramer_W (x := x) i
    rw [hdet] at this
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hP, hα, hβ]
    linear_combination ε * this
  have hu : x 3 - x 2 = s • (x 4 - x 0) + (x 5 - x 2) := by
    ext i
    have := congrArg (fun v : ℝ³ => v i) hx3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_smul] at this ⊢
    linarith
  -- a = b = 0
  have ea : ⟪x 5 - x 0, x 5 - x 2⟫ * P = α * ⟪x 5 - x 0, x 4 - x 0⟫ + β * ⟪x 5 - x 0, x 6 - x 0⟫ := by
    have := congrArg (fun v : ℝ³ => ⟪x 5 - x 0, v⟫) hW
    simp only [inner_smul_right, inner_add_right] at this
    linarith
  have e5u : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    rw [inner_sub_left, h5, sub_self]
  have e5u' : ⟪x 5 - x 0, x 3 - x 2⟫ = s * ⟪x 5 - x 0, x 4 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 2⟫ := by
    rw [hu, inner_add_right, inner_smul_right]
  set a := ⟪x 5 - x 0, x 4 - x 0⟫ with ha
  set b := ⟪x 5 - x 0, x 6 - x 0⟫ with hb
  have hβ0 : β < 0 := hQ
  have hα0 : 0 < α := hD2
  have h1 : 0 ≤ a := by
    have : s * a = -⟪x 5 - x 0, x 5 - x 2⟫ := by linarith
    by_contra hneg; push Not at hneg
    linarith [mul_pos hs (neg_pos.mpr hneg)]
  have h2 : a ≤ 0 := by
    by_contra hneg; push Not at hneg
    have : ⟪x 5 - x 0, x 5 - x 2⟫ * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha5 hPpos.le
    linarith [mul_pos hα0 hneg, mul_nonneg_of_nonpos_of_nonpos hβ0.le ha0]
  have ha_ : a = 0 := le_antisymm h2 h1
  have hb_ : b = 0 := by
    have : β * b = 0 := by
      have := ea; rw [ha_] at this
      have h3 : ⟪x 5 - x 0, x 5 - x 2⟫ * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha5 hPpos.le
      have h4 : 0 ≤ β * b := mul_nonneg_of_nonpos_of_nonpos hβ0.le ha0
      linarith
    exact (mul_eq_zero.mp this).resolve_left hβ0.ne
  -- coefficients
  have hvec : x 3 - x 2 = (s + α / P) • (x 4 - x 0) + (β / P) • (x 6 - x 0) := by
    ext i
    have hWi := congrArg (fun v : ℝ³ => v i) hW
    have hui := congrArg (fun v : ℝ³ => v i) hu
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hWi hui ⊢
    have : (x 5 i - x 2 i) = (α * (x 4 i - x 0 i) + β * (x 6 i - x 0 i)) / P :=
      (eq_div_iff hPpos.ne').mpr (by linarith)
    rw [hui, this]; ring
  have hG4 : ⟪F.N 6, x 4 - x 0⟫ = 0 := by
    have h35 := x35_of_t1 hx3 rfl
    have : ⟪F.N 6, x 3 - x 5⟫ = 0 := perp24 F 6 3 5 (by decide) (by decide)
    rw [h35, inner_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  refine ⟨s + α / P, β / P, by positivity, div_neg_of_neg_of_pos hβ0 hPpos, ?_,
    by linarith [div_pos hα0 hPpos], hvec, ha_, hb_, hG4, ?_⟩
  · have n0 := F.neg 8 0 (by decide)
    have n2 := F.neg 8 2 (by decide)
    have e4 := F.inner_sub 8 4 0
    have e6 := F.inner_sub 8 6 0
    have e32 := F.inner_sub 8 3 2
    rw [F.zero 8 4 (by decide)] at e4
    rw [F.zero 8 6 (by decide)] at e6
    rw [F.zero 8 3 (by decide)] at e32
    have c := congrArg (fun v : ℝ³ => ⟪F.N 8, v⟫) hvec
    simp only [inner_add_right, inner_smul_right] at c
    rw [e4, e6, e32] at c
    have hm : 0 < -F.f 8 (x 0) := by linarith
    have : 0 < (s + α / P + β / P) * (-F.f 8 (x 0)) := by linarith
    exact pos_of_mul_pos_left this hm.le |> fun h => by linarith
  · have c := congrArg (fun v : ℝ³ => ⟪F.N 6, v⟫) hW
    simp only [inner_add_right, inner_smul_right] at c
    have z : ⟪F.N 6, x 5 - x 2⟫ = 0 := perp24 F 6 5 2 (by decide) (by decide)
    rw [z, hG4] at c
    have : β * ⟪F.N 6, x 6 - x 0⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hβ0.ne

/-- Rim `![1,2,3,4,0,6]`. -/
def c123406 : ZMod 6 → Fin 7 := ![1, 2, 3, 4, 0, 6]
/-- Rim `![1,2,5,3,4,6]`. -/
def c125346 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

private theorem inj_c123406 : Function.Injective c123406 := by
  intro i j h
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hZ j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [c123406]

private theorem inj_c125346 : Function.Injective c125346 := by
  intro i j h
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hZ j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [c125346]

private theorem robUniLex_123406 (z : ZMod 6 → ℝ × ℝ × ℝ)
    (h50 : LexLt3 (z 5) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h23 : LexLt3 (z 2) (z 3)) (h34 : LexLt3 (z 3) (z 4)) (h54 : LexLt3 (z 5) (z 4)) :
    RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(5, 0)], [(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)], [(5, 4)]]
    ⟨h50, h01, h12, h23, h34, h54⟩ (by decide)

private theorem robUniLex_125346 (z : ZMod 6 → ℝ × ℝ × ℝ)
    (h50 : LexLt3 (z 5) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h32 : LexLt3 (z 3) (z 2)) (h43 : LexLt3 (z 4) (z 3)) (h54 : LexLt3 (z 5) (z 4)) :
    RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(5, 0)], [(0, 1)], [(1, 2)], [(3, 2)], [(4, 3)], [(5, 4)]]
    ⟨h50, h01, h12, h32, h43, h54⟩ (by decide)

section
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

end

end


/-! ## Case I (q46 <= 0): view (e5, e4, x2 - x3) -/

def c25346 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def c12536 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def c2536 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

private theorem inj_c25346 : Function.Injective c25346 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c25346]
private theorem inj_c12536 : Function.Injective c12536 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c12536]
private theorem inj_c2536 : Function.Injective c2536 := by
  intro i j h
  have hZ : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl <;>
    simp_all [c2536]

private theorem robUniLex_I1 (z : ZMod 6 → ℝ × ℝ × ℝ)
    (h50 : LexLt3 (z 5) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h23 : LexLt3 (z 2) (z 3)) (h43 : LexLt3 (z 4) (z 3)) (h54 : LexLt3 (z 5) (z 4)) :
    RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(5, 0)], [(0, 1)], [(1, 2)], [(2, 3)], [(4, 3)], [(5, 4)]]
    ⟨h50, h01, h12, h23, h43, h54⟩ (by decide)
private theorem robUniLex_I2 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h40 : LexLt3 (z 4) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h32 : LexLt3 (z 3) (z 2)) (h43 : LexLt3 (z 4) (z 3)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(4, 0)], [(0, 1)], [(1, 2)], [(3, 2)], [(4, 3)]]
    ⟨h40, h01, h12, h32, h43⟩ (by decide)
private theorem robUniLex_I3 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h40 : LexLt3 (z 4) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h23 : LexLt3 (z 2) (z 3)) (h43 : LexLt3 (z 4) (z 3)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(4, 0)], [(0, 1)], [(1, 2)], [(2, 3)], [(4, 3)]]
    ⟨h40, h01, h12, h23, h43⟩ (by decide)
private theorem robUniLex_I4 (z : ZMod 4 → ℝ × ℝ × ℝ)
    (h30 : LexLt3 (z 3) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2))
    (h32 : LexLt3 (z 3) (z 2)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(3, 0)], [(0, 1)], [(1, 2)], [(3, 2)]]
    ⟨h30, h01, h12, h32⟩ (by decide)

noncomputable def Tr199 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ × ℝ × ℝ :=
  (⟪x i, x 5 - x 0⟫, ⟪x i, x 4 - x 0⟫, ⟪x i, x 2 - x 3⟫)

private theorem lexPos3_or (a b c : ℝ) (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inl (neg_pos.mpr h))
  · rcases lt_trichotomy b 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.mpr h2)⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, hc⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
  · exact Or.inl (Or.inl h)

private theorem inn_comb (e4 e5 e6 w : ℝ³) (c4 c5 c6 : ℝ) :
    ⟪c4 • e4 + c5 • e5 + c6 • e6, w⟫ = c4 * ⟪e4, w⟫ + c5 * ⟪e5, w⟫ + c6 * ⟪e6, w⟫ := by
  simp only [inner_add_left, real_inner_smul_left]
private theorem inn_comb2 (e4 e5 w : ℝ³) (c4 c5 : ℝ) :
    ⟪c4 • e4 + c5 • e5, w⟫ = c4 * ⟪e4, w⟫ + c5 * ⟪e5, w⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

section
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

private theorem cne_of (F : S0xFac 9 s0x_S24 x) : cross (x 4 - x 0) (x 6 - x 0) ≠ 0 := by
  intro hc
  obtain ⟨ε, _, hD3, _⟩ := sgn_dets F
  have c0 := congrArg (fun v : ℝ³ => v 0) hc
  have c1 := congrArg (fun v : ℝ³ => v 1) hc
  have c2 := congrArg (fun v : ℝ³ => v 2) hc
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply, PiLp.zero_apply] at c0 c1 c2
  have : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) = 0 := by
    simp only [det3_expand, PiLp.sub_apply]
    linear_combination (-(x 5 0 - x 0 0)) * c0 + (-(x 5 1 - x 0 1)) * c1 + (-(x 5 2 - x 0 2)) * c2
  rw [this, mul_zero] at hD3; exact lt_irrefl _ hD3

private theorem baseDn (t : Fin 9) (ht : t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9))) :
    LexPos3 (-⟪F.N t, x 5 - x 0⟫) (-⟪F.N t, x 4 - x 0⟫) (-⟪F.N t, x 2 - x 3⟫) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ?_
    rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero, neg_pos]; exact F.neg 0 5 (by decide)
  · refine Or.inl ?_
    rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero, neg_pos]; exact F.neg 1 5 (by decide)
  · refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_zero, neg_zero]
    · rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero, neg_pos]; exact F.neg 2 4 (by decide)
  · refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide), sub_zero, neg_zero]
    · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_zero, neg_zero]
    · rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero, neg_pos]; exact F.neg 3 2 (by decide)
  · refine Or.inl ?_
    rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero, neg_pos]; exact F.neg 4 5 (by decide)

private theorem baseUp6 : LexPos3 ⟪F.N 6, x 5 - x 0⟫ ⟪F.N 6, x 4 - x 0⟫ ⟪F.N 6, x 2 - x 3⟫ := by
  refine Or.inl ?_
  rw [F.inner_sub, F.zero 6 5 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 0 (by decide))

private theorem leafIa (hF : LexPos3 ⟪F.N 5, x 5 - x 0⟫ ⟪F.N 5, x 4 - x 0⟫ ⟪F.N 5, x 2 - x 3⟫)
    (hH : LexPos3 ⟪F.N 7, x 5 - x 0⟫ ⟪F.N 7, x 4 - x 0⟫ ⟪F.N 7, x 2 - x 3⟫)
    (hI : LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 3⟫)
    (l61 : LexLt3 (Tr199 x 6) (Tr199 x 1)) (l12 : LexLt3 (Tr199 x 1) (Tr199 x 2))
    (l25 : LexLt3 (Tr199 x 2) (Tr199 x 5)) (l53 : LexLt3 (Tr199 x 5) (Tr199 x 3))
    (l43 : LexLt3 (Tr199 x 4) (Tr199 x 3)) (l64 : LexLt3 (Tr199 x 6) (Tr199 x 4)) :
    HasInwardMotion (univ.image x) := by
  let U0 : Finset (Fin 9) := {5, 6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 3, 4}
  have hcyc : S0xCycUD s0x_S24 c125346 U0 Dn0 := by decide
  refine LexCell.hasInwardMotion_of_lexCell (by norm_num : 4 ≤ 6) F
    (EdgeViewLink.inj_of_fac24 F) inj_c125346 hcyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 3) ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hF
    · exact baseUp6 F
    · exact hH
    · exact hI
  · intro t ht
    exact baseDn F t ht
  · exact robUniLex_I1 _ (by simpa [c125346, Tr199] using l61) (by simpa [c125346, Tr199] using l12)
      (by simpa [c125346, Tr199] using l25) (by simpa [c125346, Tr199] using l53)
      (by simpa [c125346, Tr199] using l43) (by simpa [c125346, Tr199] using l64)

private theorem leafIb (hF : LexPos3 (-⟪F.N 5, x 5 - x 0⟫) (-⟪F.N 5, x 4 - x 0⟫) (-⟪F.N 5, x 2 - x 3⟫))
    (hH : LexPos3 ⟪F.N 7, x 5 - x 0⟫ ⟪F.N 7, x 4 - x 0⟫ ⟪F.N 7, x 2 - x 3⟫)
    (hI : LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, x 4 - x 0⟫ ⟪F.N 8, x 2 - x 3⟫)
    (l62 : LexLt3 (Tr199 x 6) (Tr199 x 2)) (l25 : LexLt3 (Tr199 x 2) (Tr199 x 5))
    (l53 : LexLt3 (Tr199 x 5) (Tr199 x 3)) (l43 : LexLt3 (Tr199 x 4) (Tr199 x 3))
    (l64 : LexLt3 (Tr199 x 6) (Tr199 x 4)) :
    HasInwardMotion (univ.image x) := by
  let U0 : Finset (Fin 9) := {6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
  have hcyc : S0xCycUD s0x_S24 c25346 U0 Dn0 := by decide
  refine LexCell.hasInwardMotion_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_c25346 hcyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 3) ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact baseUp6 F
    · exact hH
    · exact hI
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact hF
  · exact robUniLex_I2 _ (by simpa [c25346, Tr199] using l62) (by simpa [c25346, Tr199] using l25)
      (by simpa [c25346, Tr199] using l53) (by simpa [c25346, Tr199] using l43)
      (by simpa [c25346, Tr199] using l64)

private theorem leafIc (hF : LexPos3 ⟪F.N 5, x 5 - x 0⟫ ⟪F.N 5, x 4 - x 0⟫ ⟪F.N 5, x 2 - x 3⟫)
    (hH : LexPos3 ⟪F.N 7, x 5 - x 0⟫ ⟪F.N 7, x 4 - x 0⟫ ⟪F.N 7, x 2 - x 3⟫)
    (hI : LexPos3 (-⟪F.N 8, x 5 - x 0⟫) (-⟪F.N 8, x 4 - x 0⟫) (-⟪F.N 8, x 2 - x 3⟫))
    (l61 : LexLt3 (Tr199 x 6) (Tr199 x 1)) (l12 : LexLt3 (Tr199 x 1) (Tr199 x 2))
    (l25 : LexLt3 (Tr199 x 2) (Tr199 x 5)) (l53 : LexLt3 (Tr199 x 5) (Tr199 x 3))
    (l63 : LexLt3 (Tr199 x 6) (Tr199 x 3)) :
    HasInwardMotion (univ.image x) := by
  let U0 : Finset (Fin 9) := {5, 6, 7}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 8}
  have hcyc : S0xCycUD s0x_S24 c12536 U0 Dn0 := by decide
  refine LexCell.hasInwardMotion_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_c12536 hcyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 3) ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hF
    · exact baseUp6 F
    · exact hH
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact hI
  · exact robUniLex_I3 _ (by simpa [c12536, Tr199] using l61) (by simpa [c12536, Tr199] using l12)
      (by simpa [c12536, Tr199] using l25) (by simpa [c12536, Tr199] using l53)
      (by simpa [c12536, Tr199] using l63)

private theorem leafId (hF : LexPos3 (-⟪F.N 5, x 5 - x 0⟫) (-⟪F.N 5, x 4 - x 0⟫) (-⟪F.N 5, x 2 - x 3⟫))
    (hH : LexPos3 ⟪F.N 7, x 5 - x 0⟫ ⟪F.N 7, x 4 - x 0⟫ ⟪F.N 7, x 2 - x 3⟫)
    (hI : LexPos3 (-⟪F.N 8, x 5 - x 0⟫) (-⟪F.N 8, x 4 - x 0⟫) (-⟪F.N 8, x 2 - x 3⟫))
    (l62 : LexLt3 (Tr199 x 6) (Tr199 x 2)) (l25 : LexLt3 (Tr199 x 2) (Tr199 x 5))
    (l53 : LexLt3 (Tr199 x 5) (Tr199 x 3)) (l63 : LexLt3 (Tr199 x 6) (Tr199 x 3)) :
    HasInwardMotion (univ.image x) := by
  let U0 : Finset (Fin 9) := {6, 7}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
  have hcyc : S0xCycUD s0x_S24 c2536 U0 Dn0 := by decide
  refine LexCell.hasInwardMotion_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_c2536 hcyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 3) ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact baseUp6 F
    · exact hH
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact baseDn F _ (by decide)
    · exact hF
    · exact hI
  · exact robUniLex_I4 _ (by simpa [c2536, Tr199] using l62) (by simpa [c2536, Tr199] using l25)
      (by simpa [c2536, Tr199] using l53) (by simpa [c2536, Tr199] using l63)
end


section
variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 2000000 in

end


section
variable {x : Fin 7 → ℝ³}

private theorem hd_id (i j : Fin 7) :
    ⟪x i, x 0 - x 6⟫ - ⟪x j, x 0 - x 6⟫ = -⟪x i - x j, x 6 - x 0⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- Depth facts at `b = x0 - x6` shared by cases II and III. -/
private theorem depth_facts (F : S0xFac 9 s0x_S24 x) {s : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0))
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha0 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hq : 0 < ⟪x 4 - x 0, x 6 - x 0⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    ⟪x 4 - x 0, x 6 - x 0⟫ < ⟪x 6 - x 0, x 6 - x 0⟫ ∧
    ⟪x 3, x 0 - x 6⟫ - ⟪x 5, x 0 - x 6⟫ = -(s * ⟪x 4 - x 0, x 6 - x 0⟫) ∧
    ⟪x 3, x 0 - x 6⟫ - ⟪x 4, x 0 - x 6⟫ = -((s - 1) * ⟪x 4 - x 0, x 6 - x 0⟫) ∧
    ⟪x 4, x 0 - x 6⟫ - ⟪x 0, x 0 - x 6⟫ = -⟪x 4 - x 0, x 6 - x 0⟫ ∧
    ⟪x 6, x 0 - x 6⟫ - ⟪x 4, x 0 - x 6⟫ = -(⟪x 6 - x 0, x 6 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫) ∧
    ⟪x 6, x 0 - x 6⟫ - ⟪x 0, x 0 - x 6⟫ = -⟪x 6 - x 0, x 6 - x 0⟫ ∧
    ⟪F.N 6, x 6 - x 0⟫ = 0 ∧ ⟪F.N 6, x 4 - x 0⟫ = 0 := by
  obtain ⟨al, be, hal, hbe, hsum, hsal, hu, ha, hb, hG4, hG6⟩ := t1_core F hs rfl hx3 hE0 h5 ha5 ha0
  have hq' : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 6 - x 0⟫ := real_inner_comm (x 4 - x 0) (x 6 - x 0)
  have hz : ⟪x 6 - x 0, x 3 - x 2⟫ < 0 := by rw [inner_sub_left]; linarith
  rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, hq'] at hz
  have h66 : ⟪x 4 - x 0, x 6 - x 0⟫ < ⟪x 6 - x 0, x 6 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith [mul_pos hsum hq, mul_nonneg (neg_nonneg.mpr hbe.le) (sub_nonneg.mpr hc)]
  have h35 := x35_of_t1 hx3 rfl
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) := by
    ext i
    have h1 := congrArg (fun v : ℝ³ => v i) hx3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    linarith
  have hb' : ⟪x 5 - x 0, x 6 - x 0⟫ = 0 := hb
  refine ⟨h66, ?_, ?_, ?_, ?_, ?_, hG6, hG4⟩
  · rw [hd_id, h35, real_inner_smul_left]
  · rw [hd_id, h34, inn_comb2, hb']; ring
  · rw [hd_id]
  · rw [hd_id]
    have : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_left]
  · rw [hd_id]

/-- Residue: facet `H` is up (or tied) at the view `(e5, e4, x2 - x3)` when `s > 1`, `q46 ≤ 0`. -/
def MidG0SeamRT1H : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  t = 1 →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫ →
  ⟪x 4 - x 0, x 6 - x 0⟫ ≤ 0 → 1 < s → 0 ≤ ⟪F.N 7, x 5 - x 0⟫

end

end Minimality.MidG0SeamT1B

namespace Minimality.MidG0SeamT1B

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly

end Minimality.MidG0SeamT1B
