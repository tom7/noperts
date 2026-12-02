module

public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1K0QB

Right-angle chord-64 residue of ResK0K, Carbon A126 item 3 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A126 CHECK 2, 0 failures on 575k points): Q-view cells lexAny_of_Q_67, _567, _1567, _01567 (workflow ra-q-ties-v5: haiku PARTIAL -> sonnet PROVED; land step relanded by hand).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false



open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}



def qbRim67 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def qbRim567 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def qbRim1567 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 6]
def qbRim01567 : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]

theorem qb_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, qU x⟫ = -(1 / vmB x) * (F.f k (x 3) - F.f k (x 4)) - (1 / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  unfold qU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]; ring

theorem qb_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [qb_pair, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hC) (neg_pos.2 f6)]

theorem qb_f4 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [qb_pair, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f3)]

theorem qb_f7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, qU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [qb_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f4), mul_pos (one_div_pos.2 hC) (neg_pos.2 f4)]

theorem qb_f8a (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, qU x⟫ = 0 := by
  rw [qb_pair, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qb_f8b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qb_f8c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

/-- `t * beta_2 >= 1` (part of `vm_bonus`). -/
theorem qb_tbe (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hDK : k0DK x ≤ 0) : 1 ≤ t * vmBe x := by
  have ha4 := vm_a4_pos F
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e4 := vm_expand F hc hRA hdec 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have f4x3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have f4x2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f4x5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hrel : F.f 4 (x 3) = t * F.f 4 (x 5) := by
    have h := congrArg (fun w => ⟪F.N 4, w⟫) (v4063_vec1 (x := x) hdec)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at h
    simp only [sub_zero] at h
    linarith
  set be := ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x with hbe
  have e4' : F.f 4 (x 2) = be * F.f 4 (x 3) := by
    simp only [sub_zero, mul_zero, add_zero] at e4; linarith
  have S := k0_S48_4 F hkJ
  rw [F.inner_sub] at S
  have hS : F.f 4 (x 2) - F.f 4 (x 5) ≤ 0 := by
    have : oblX0 x 4 * (F.f 4 (x 2) - F.f 4 (x 5)) ≤ 0 := by
      rw [S]; nlinarith [mul_nonneg (neg_nonneg.2 hDK) (neg_nonneg.2 f4x2.le)]
    by_contra hn
    nlinarith [mul_pos ha4 (not_le.1 hn)]
  have hb1 : 1 ≤ t * be := by
    by_contra hn
    have := not_le.1 hn
    nlinarith [mul_pos ht (neg_pos.2 f4x3)]
  exact hb1

theorem qb_x5 {s t : ℝ} (ht : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 4 = (1 / t) • (x 3 - x 4) + ((s + t - 1) / t) • (x 0 - x 4) := by
  have h : t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hdec
  have h2 : x 5 - x 4 = (1 / t) • (t • (x 5 - x 4)) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul]
  have e : 1 / t * (s + t - 1) = (s + t - 1) / t := by ring
  rw [h2, h, smul_add, smul_smul, e]

/-- All needed inner products of the vertices with the three level vectors, relative to `x 4`. -/
theorem qb_vals (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) :
    (⟪x 0 - x 4, qU x⟫ = 0 ∧ ⟪x 0 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 0 - x 4, x 4 - x 0⟫ = -vmA x) ∧
    (⟪x 3 - x 4, qU x⟫ = -1 ∧ ⟪x 3 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 4 - x 0⟫ = 0) ∧
    (⟪x 6 - x 4, qU x⟫ = -1 ∧ ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0) ∧
    (⟪x 2 - x 4, qU x⟫ = -(vmBe x + vmGa x) ∧ ⟪x 2 - x 4, x 4 - x 0⟫ = -(vmAl x * vmA x)) ∧
    (⟪x 5 - x 4, qU x⟫ = -(1 / t) ∧ ⟪x 5 - x 4, x 6 - x 4⟫ = 0 ∧
      ⟪x 5 - x 4, x 4 - x 0⟫ = -((s + t - 1) / t * vmA x)) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hneg : x 4 - x 0 = -(x 0 - x 4) := by abel
  have hAA : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hCC : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have key : ∀ y, ⟪y, qU x⟫ = -(1 / vmB x) * ⟪y, x 3 - x 4⟫ - (1 / vmC x) * ⟪y, x 6 - x 4⟫ := by
    intro y; unfold qU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have k2 : ∀ y, ⟪y, x 4 - x 0⟫ = -⟪y, x 0 - x 4⟫ := by
    intro y; rw [hneg, inner_neg_right]
  have hb2 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
  have hg2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
  have ha2 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
  have h5 := qb_x5 ht hdec
  have i5b : ⟪x 5 - x 4, x 3 - x 4⟫ = (1 / t) * vmB x := by
    rw [h5, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBB, hRA]; ring
  have i5c : ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by
    rw [h5, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBC, hAC]; ring
  have i5a : ⟪x 5 - x 4, x 0 - x 4⟫ = ((s + t - 1) / t) * vmA x := by
    rw [h5, inner_add_left, real_inner_smul_left, real_inner_smul_left, hAA, hBA]; ring
  refine ⟨⟨?_, hAC, ?_⟩, ⟨?_, hBC, ?_⟩, ⟨?_, hCC, ?_⟩, ⟨?_, ?_⟩, ⟨?_, i5c, ?_⟩⟩
  · rw [key, hRA, hAC]; ring
  · rw [k2, hAA]
  · rw [key, hBB, hBC]; (field_simp ; ring)
  · rw [k2, hBA]; ring
  · rw [key, hCB, hCC]; (field_simp ; ring)
  · rw [k2, hCA]; ring
  · rw [key, hb2, hg2]; (field_simp ; ring)
  · rw [k2, ha2]
  · rw [key, i5b, i5c]; (field_simp <;> ring)
  · rw [k2, i5a]

theorem qb_lex_chain (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (hk7 : 0 < wKap7 x) (ht1 : t ≤ 1) :
    LexLt3 (lexZ F qL (qFr x) 2) (lexZ F qL (qFr x) 5) ∧
    LexLt3 (lexZ F qL (qFr x) 5) (lexZ F qL (qFr x) 3) ∧
    LexLt3 (lexZ F qL (qFr x) 3) (lexZ F qL (qFr x) 6) ∧
    LexLt3 (lexZ F qL (qFr x) 6) (lexZ F qL (qFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d3⟩, ⟨e1, e2, e3⟩⟩ :=
    qb_vals F hc hRA hdec ht0
  have hga := vm_gamma_pos F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have hbg : 1 < vmBe x + vmGa x := by
    have : 0 < vmBe x + vmGa x - 1 := by
      unfold wKap7 at hk7
      exact (div_pos_iff_of_pos_right hal).1 hk7
    linarith
  have hk := qb_tbe F hkJ hc hRA hdec ht0 hDK
  have hbt : 1 / t ≤ vmBe x := by rw [div_le_iff₀ ht0]; linarith
  have sub : ∀ (v : Fin 7) (u : ℝ³), ⟪x v - x 4, u⟫ = ⟪x v, u⟫ - ⟪x 4, u⟫ := fun v u => inner_sub_left _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show LexLt3 (⟪x 2, qU x⟫, ⟪x 2, x 6 - x 4⟫, ⟪x 2, x 4 - x 0⟫)
      (⟪x 5, qU x⟫, ⟪x 5, x 6 - x 4⟫, ⟪x 5, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have := sub 2 (qU x); have := sub 5 (qU x)
    linarith
  · show LexLt3 (⟪x 5, qU x⟫, ⟪x 5, x 6 - x 4⟫, ⟪x 5, x 4 - x 0⟫)
      (⟪x 3, qU x⟫, ⟪x 3, x 6 - x 4⟫, ⟪x 3, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    have s1 := sub 5 (qU x); have s2 := sub 3 (qU x)
    have s3 := sub 5 (x 6 - x 4); have s4 := sub 3 (x 6 - x 4)
    have s5 := sub 5 (x 4 - x 0); have s6 := sub 3 (x 4 - x 0)
    rcases lt_or_eq_of_le ht1 with h | h
    · left
      have : 1 < 1 / t := (one_lt_div ht0).2 h
      linarith
    · right
      have e : 1 / t = 1 := by rw [h]; norm_num
      have e' : (s + t - 1) / t = s := by rw [h]; ring
      rw [e'] at e3
      refine ⟨by linarith, Or.inr ⟨by linarith, ?_⟩⟩
      nlinarith [mul_pos hs hA]
  · show LexLt3 (⟪x 3, qU x⟫, ⟪x 3, x 6 - x 4⟫, ⟪x 3, x 4 - x 0⟫)
      (⟪x 6, qU x⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    have s1 := sub 3 (qU x); have s2 := sub 6 (qU x)
    have s3 := sub 3 (x 6 - x 4); have s4 := sub 6 (x 6 - x 4)
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 6, qU x⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 4 - x 0⟫)
      (⟪x 0, qU x⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have := sub 6 (qU x); have := sub 0 (qU x)
    linarith



/-- General form of `lexAny_of_Q_67`: drops the unused hypotheses `hst hB3`. -/
theorem lexAny_of_Q_67_g
    (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : 0 < ⟪F.N 5, qU x⟫)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1)
    : Gen.LexAny F := by
  obtain ⟨l25, l53, l36, l60⟩ := qb_lex_chain F hkJ hc hRA hdec hs ht0 hDK hk7 ht1
  refine lexAny_of_view F qL (qFr x) qbRim67 ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)) ({6, 7} : Finset (Fin 9))
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qb_f3 F, qb_f4 F, h5, h6, qb_f7 F, qb_f8a F, qb_f8b F, qb_f8c F⟩
    [] trivial [] trivial [[(2, 5)], [(5, 3)], [(3, 6)]] ⟨l25, l53, l36⟩ (by decide)

theorem lexAny_of_Q_67 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : 0 < ⟪F.N 5, qU x⟫)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) : Gen.LexAny F :=
  lexAny_of_Q_67_g F hkJ hc hRA hdec hs ht0 hDK.le hk7 h0 h1 h2 h5 h6 ht1

/-- General form of `lexAny_of_Q_567`: drops the unused hypotheses `hst hB3`. -/
theorem lexAny_of_Q_567_g
    (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1)
    : Gen.LexAny F := by
  obtain ⟨l25, l53, l36, l60⟩ := qb_lex_chain F hkJ hc hRA hdec hs ht0 hDK hk7 ht1
  refine lexAny_of_view F qL (qFr x) qbRim567 ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)) ({5, 6, 7} : Finset (Fin 9))
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qb_f3 F, qb_f4 F, h5, h6, qb_f7 F, qb_f8a F, qb_f8b F, qb_f8c F⟩
    [] trivial [] trivial [[(2, 5)], [(5, 3)], [(3, 6)]] ⟨l25, l53, l36⟩ (by decide)

theorem lexAny_of_Q_567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) : Gen.LexAny F :=
  lexAny_of_Q_567_g F hkJ hc hRA hdec hs ht0 hDK.le hk7 h0 h1 h2 h5 h6 ht1

/-- General form of `lexAny_of_Q_1567`: drops the unused hypotheses `hst hB3`. -/
theorem lexAny_of_Q_1567_g
    (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1)
    : Gen.LexAny F := by
  obtain ⟨l25, l53, l36, l60⟩ := qb_lex_chain F hkJ hc hRA hdec hs ht0 hDK hk7 ht1
  refine lexAny_of_view F qL (qFr x) qbRim1567 ({0, 2, 3, 4, 8} : Finset (Fin 9)) ({1, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qb_f3 F, qb_f4 F, h5, h6, qb_f7 F, qb_f8a F, qb_f8b F, qb_f8c F⟩
    [] trivial [] trivial [[(2, 5)], [(5, 3)], [(3, 6)], [(6, 0)]] ⟨l25, l53, l36, l60⟩ (by decide)

theorem lexAny_of_Q_1567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) : Gen.LexAny F :=
  lexAny_of_Q_1567_g F hkJ hc hRA hdec hs ht0 hDK.le hk7 h0 h1 h2 h5 h6 ht1

/-- General form of `lexAny_of_Q_01567`: drops the unused hypotheses `hst hB3`. -/
theorem lexAny_of_Q_01567_g
    (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1)
    : Gen.LexAny F := by
  obtain ⟨l25, l53, l36, l60⟩ := qb_lex_chain F hkJ hc hRA hdec hs ht0 hDK hk7 ht1
  refine lexAny_of_view F qL (qFr x) qbRim01567 ({2, 3, 4, 8} : Finset (Fin 9)) ({0, 1, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qb_f3 F, qb_f4 F, h5, h6, qb_f7 F, qb_f8a F, qb_f8b F, qb_f8c F⟩
    [] trivial [] trivial [[(2, 5)], [(5, 3)], [(3, 6)], [(6, 0)]] ⟨l25, l53, l36, l60⟩ (by decide)

theorem lexAny_of_Q_01567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    (ht1 : t ≤ 1) : Gen.LexAny F :=
  lexAny_of_Q_01567_g F hkJ hc hRA hdec hs ht0 hDK.le hk7 h0 h1 h2 h5 h6 ht1

end Minimality.T24.OSpec
