module

public import MathlibSubset
public import Minimality.Type24OffOB1J0Disp
public import Minimality.Type24OffOB1J0II2Slab

/-!
# Type24OffOB1J0RegI

J0 regime I (type 24 off OB1, s <= 1, kOm < 0) closed by one corner-pencil cell: the cell C/25346 at the view -u(w), u(w) = e_A/A - (w/B) e_B (j0pc_C25346), with the view parameter w chosen in an explicit interval (j0wI_exists); when an end of the interval fails, the landed letters D05 / D35p apply (j0dispI_D05_hyps, j0dispI_D35p_hyps).  The three facts the interval needs come from the piece negations: not Hi gives the strict pair (1 - s) al A < be B (j0pI_hi, j0pI_noTie); not J0TiltOK (sigma = -) gives t be > 1 and (1 - t) al < m be (j0pI_tiltm via the rank lemmas jr_rankG3 / jr_rankG2, j0pI_hbt, j0pI_hE53).  j0I_close / j0I_close_res: the regime I residue gives Gen.LexAny.  Also the regime IV facts j0pIV_hi (X2 < 0 or X5 > 0) and j0pIV_noTie.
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

private theorem jrI_posdiv {E X t : ℝ} (ht : 0 < t) (h : E = X / t) (hX : 0 < X) : 0 < E := by
  rw [h]; exact div_pos hX ht

private theorem jrI_lexdiv {a b c t : ℝ} (ht : 0 < t) (h : LexPos3 a b c) : LexPos3 (a / t) b c := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl (div_pos h ht)
  · exact Or.inr ⟨by rw [h0, zero_div], h1⟩

private theorem jrI_ip {s t : ℝ} (hRA : J64RA64w x) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (α β γ p q r : ℝ) :
    ⟪α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4), p • (x 0 - x 4) + q • (x 3 - x 4) + r • (x 6 - x 4)⟫
      = α * p * vmA x + β * q * vmB x + γ * r * vmC x := by
  obtain ⟨hab, hac, hbc⟩ := jc_orth hRA hd
  have hba : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hbc
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, hac, hbc,
    hba, hca, hcb]
  unfold vmA vmB vmC; ring

private theorem jrI_e5 {s t : ℝ} (ht0 : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 0 = ((s + t - 1) / t - 1) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
  rw [show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, jc_x5 ht0 hd]; module

private theorem jrI_coord (hRA : J64RA64w x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (y : ℝ³) (α β γ : ℝ)
    (hy : y = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4)) :
    ⟪y, x 5 - x 0⟫ = (β * vmB x - (1 - s) * α * vmA x) / t := by
  rw [hy, jrI_e5 ht0 hd, jrI_ip hRA hd]
  field_simp
  ring

private theorem jrI_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (v w : Fin 7)
    (α β γ α' β' γ' : ℝ)
    (hv : x v - x 4 = α • (x 0 - x 4) + β • (x 3 - x 4) + γ • (x 6 - x 4))
    (hw : x w - x 4 = α' • (x 0 - x 4) + β' • (x 3 - x 4) + γ' • (x 6 - x 4))
    (h : LexPos3 ((β' * vmB x - (1 - s) * α' * vmA x) - (β * vmB x - (1 - s) * α * vmA x))
      (-(α' * vmA x) - -(α * vmA x)) (-(γ' * F.f 3 (x 6)) - -(γ * F.f 3 (x 6)))) :
    LexLt3 (⟪x v, x 5 - x 0⟫, ⟪x v, x 4 - x 0⟫, ⟪x v, -F.N 3⟫)
      (⟪x w, x 5 - x 0⟫, ⟪x w, x 4 - x 0⟫, ⟪x w, -F.N 3⟫) := by
  have e : ∀ y : ℝ³, ⟪x w, y⟫ - ⟪x v, y⟫ = ⟪x w - x 4, y⟫ - ⟪x v - x 4, y⟫ := by
    intro y; rw [inner_sub_left, inner_sub_left]; ring
  obtain ⟨-, v2, v3⟩ := jc_coord F hRA hd _ α β γ hv
  obtain ⟨-, w2, w3⟩ := jc_coord F hRA hd _ α' β' γ' hw
  have v1 := jrI_coord hRA hd ht0 _ α β γ hv
  have w1 := jrI_coord hRA hd ht0 _ α' β' γ' hw
  unfold LexLt3
  simp only [e, v1, v2, v3, w1, w2, w3]
  have := jrI_lexdiv ht0 h
  rwa [sub_div] at this

/-- rank lemma, case G3 -/
private theorem jr_rankG3 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (L10 : LexLt3 (z 1) (z 0)) (L12 : LexLt3 (z 1) (z 2)) (L13 : LexLt3 (z 1) (z 3))
    (L14 : LexLt3 (z 1) (z 4)) (L02 : LexLt3 (z 0) (z 2)) (L03 : LexLt3 (z 0) (z 3))
    (L04 : LexLt3 (z 0) (z 4)) (L23 : LexLt3 (z 2) (z 3)) : RobUniLex z := by
  let R : ZMod 5 → ZMod 5 → Prop := fun i j =>
    (i.val, j.val) ∈ [(1, 0), (1, 2), (1, 3), (1, 4), (0, 2), (0, 3), (0, 4), (2, 3)]
  have key : ∀ B : ZMod 5, ∀ b c d : ℕ, 0 < b → b < c → c < d → d < 5 →
      (R B (B + b) ∨ R (B + c) (B + b) ∨ R B (B + d) ∨ R (B + c) (B + d)) := by
    intro B b c d hb hbc hcd hd
    interval_cases d <;> interval_cases c <;> interval_cases b <;> revert B <;> decide
  have hr : ∀ i j, R i j → LexLt3 (z i) (z j) := by
    have hi : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hi i with rfl | rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h (by decide) | assumption
  intro B b c d hb hbc hcd hd
  rcases key B b c d hb hbc hcd hd with h | h | h | h
  · exact Or.inl (hr _ _ h)
  · exact Or.inr (Or.inl (hr _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hr _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hr _ _ h)))

private theorem jr_rankG2 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (L10 : LexLt3 (z 1) (z 0)) (L12 : LexLt3 (z 1) (z 2)) (L13 : LexLt3 (z 1) (z 3))
    (L14 : LexLt3 (z 1) (z 4)) (L02 : LexLt3 (z 0) (z 2)) (L03 : LexLt3 (z 0) (z 3))
    (L04 : LexLt3 (z 0) (z 4)) (L43 : LexLt3 (z 4) (z 3)) : RobUniLex z := by
  let R : ZMod 5 → ZMod 5 → Prop := fun i j =>
    (i.val, j.val) ∈ [(1, 0), (1, 2), (1, 3), (1, 4), (0, 2), (0, 3), (0, 4), (4, 3)]
  have key : ∀ B : ZMod 5, ∀ b c d : ℕ, 0 < b → b < c → c < d → d < 5 →
      (R B (B + b) ∨ R (B + c) (B + b) ∨ R B (B + d) ∨ R (B + c) (B + d)) := by
    intro B b c d hb hbc hcd hd
    interval_cases d <;> interval_cases c <;> interval_cases b <;> revert B <;> decide
  have hr : ∀ i j, R i j → LexLt3 (z i) (z j) := by
    have hi : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    intro i j h
    rcases hi i with rfl | rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h (by decide) | assumption
  intro B b c d hb hbc hcd hd
  rcases key B b c d hb hbc hcd hd with h | h | h | h
  · exact Or.inl (hr _ _ h)
  · exact Or.inr (Or.inl (hr _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hr _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hr _ _ h)))

/-! ### piece facts, regime I -/

private theorem j0pI_hi (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫) :
    (1 - s) * vmAl x * vmA x < vmBe x * vmB x := by
  have e : ∀ v : Fin 7, ⟪x v, x 5 - x 0⟫ - ⟪x 4, x 5 - x 0⟫ = ⟪x v - x 4, x 5 - x 0⟫ := by
    intro v; rw [inner_sub_left]
  have c6 := jrI_coord hRA hd ht0 (x 6 - x 4) 0 0 1 (by module)
  have c2 := jrI_coord hRA hd ht0 (x 2 - x 4) (vmAl x) (vmBe x) (vmGa x) (jc_x2 F hRA hd)
  have e6 := e 6
  have e2 := e 2
  rw [c6] at e6
  rw [c2] at e2
  have h0 : ⟪x 6, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := by
    norm_num at e6; linarith only [e6]
  rw [h0] at hnH
  have h2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
    rcases lt_max_iff.1 hnH with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have : 0 < (vmBe x * vmB x - (1 - s) * vmAl x * vmA x) / t := by
    rw [← sub_pos] at h2; rw [e2] at h2; exact h2
  have := (div_pos_iff_of_pos_right ht0).1 this
  linarith only [this]

private theorem j0pI_noTie (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫) :
    s < 1 → vmBe x * vmB x ≠ (1 - s) * vmAl x * vmA x := fun _ h =>
  absurd (j0pI_hi F hRA hd ht0 hnH) (by rw [h]; exact lt_irrefl _)

end Minimality.T24.OSpec

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

private theorem jrI_pi5 {s t A B al be : ℝ} (hA : 0 < A) (hbe : 0 < be) (hs1 : s ≤ 1)
    (hD : (s + t - 1) * be < al) (hP : (1 - s) * al * A < be * B) :
    (1 - s) * (s + t - 1) * A < B := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1 : (1 - s) * A * ((s + t - 1) * be) ≤ (1 - s) * A * al :=
    mul_le_mul_of_nonneg_left hD.le (mul_nonneg h1s hA.le)
  have h2 : be * ((1 - s) * (s + t - 1) * A) < be * B := by linarith only [hP, h1]
  exact lt_of_mul_lt_mul_left h2 hbe.le

private theorem jrI_G3 {s t A B al be : ℝ} (hA : 0 < A) (hbe : 0 < be) (hs1 : s ≤ 1) (ht1 : t < 1)
    (hP : (1 - s) * al * A < be * B) (hf : (s + t - 1) * be ≤ (1 - t) * al) :
    (1 - s) * (s + t - 1) * A < (1 - t) * B := by
  have h1s : 0 ≤ 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h1 : (1 - s) * A * ((s + t - 1) * be) ≤ (1 - s) * A * ((1 - t) * al) :=
    mul_le_mul_of_nonneg_left hf (mul_nonneg h1s hA.le)
  have h3 : 0 < (1 - t) * (be * B - (1 - s) * al * A) := mul_pos h1t (by linarith)
  have h2 : be * ((1 - s) * (s + t - 1) * A) < be * ((1 - t) * B) := by linarith only [h1, h3]
  exact lt_of_mul_lt_mul_left h2 hbe.le

/-- G2: the pair (2 -> 5) in the lex order, branch `t be <= 1`. -/
private theorem jrI_G2 {s t A B al be : ℝ} (ht0 : 0 < t) (hA : 0 < A) (hbe : 0 < be) (hs1 : s ≤ 1)
    (hD : (s + t - 1) * be < al) (hP : (1 - s) * al * A < be * B) (hf : t * be ≤ 1) :
    LexPos3 ((1 - t * be) * B + (1 - s) * A * (t * al - (s + t - 1)))
      (A * (t * al - (s + t - 1))) 0 := by
  have hpi := jrI_pi5 hA hbe hs1 hD hP
  have h1s : 0 ≤ 1 - s := by linarith
  have hdel : 0 < al - (s + t - 1) * be := by linarith
  have e : (1 - t * be) * B + (1 - s) * A * (t * al - (s + t - 1)) =
      (1 - t * be) * (B - (1 - s) * (s + t - 1) * A) + t * (1 - s) * A * (al - (s + t - 1) * be) := by
    ring
  have T1 : 0 ≤ (1 - t * be) * (B - (1 - s) * (s + t - 1) * A) :=
    mul_nonneg (by linarith) (by linarith)
  have T2 : 0 ≤ t * (1 - s) * A * (al - (s + t - 1) * be) :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0.le h1s) hA.le) hdel.le
  by_cases hS : 0 < (1 - t * be) * B + (1 - s) * A * (t * al - (s + t - 1))
  · exact Or.inl hS
  · have hS0 : (1 - t * be) * B + (1 - s) * A * (t * al - (s + t - 1)) = 0 := by
      rw [e] at hS ⊢; linarith only [T1, T2, hS]
    have hT2 : t * (1 - s) * A * (al - (s + t - 1) * be) = 0 := by rw [e] at hS0; linarith only [T2, T1, hS]
    have hT1 : (1 - t * be) * (B - (1 - s) * (s + t - 1) * A) = 0 := by rw [e] at hS0; linarith only [T1, T2, hS]
    have hs : 1 - s = 0 := by
      rcases mul_eq_zero.1 hT2 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h ht0.ne'
          · exact h
        · exact absurd h hA.ne'
      · exact absurd h hdel.ne'
    have htb : 1 - t * be = 0 := by
      rcases mul_eq_zero.1 hT1 with h | h
      · exact h
      · exact absurd h (by linarith)
    have hs' : s = 1 := by linarith
    subst hs'
    have hal1 : 1 < al := by linarith only [htb, hD]
    refine Or.inr ⟨hS0, Or.inl ?_⟩
    linarith only [mul_pos hA (mul_pos ht0 (sub_pos.2 hal1)), hA, ht0, hal1]

set_option maxHeartbeats 2000000 in
private theorem j0pI_tiltm (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (hfail : t * vmBe x ≤ 1 ∨ (t < 1 ∧ (1 - t) * vmAl x ≥ (s + t - 1) * vmBe x)) :
    RobUniLex (fun i => (⟪x (Q45.rimP3 i), x 5 - x 0⟫, ⟪x (Q45.rimP3 i), x 4 - x 0⟫,
      ⟪x (Q45.rimP3 i), -F.N 3⟫)) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  have hm : 0 < s + t - 1 := by linarith
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hP := j0pI_hi F hRA hd ht0 hnH
  have hpi := jrI_pi5 hA hbe hs1 hD hP
  have h5 := jc_x5 ht0 hd
  have h2 := jc_x2 F hRA hd
  have h6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    module
  have h4 : x 4 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    module
  have h5' : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) +
      (0 : ℝ) • (x 6 - x 4) := by rw [h5]; module
  have pi5t : 0 < (1 / t * vmB x - (1 - s) * ((s + t - 1) / t) * vmA x) - (0 * vmB x - (1 - s) * 0 * vmA x) :=
    jrI_posdiv ht0 (by field_simp; ring) (show 0 < vmB x - (1 - s) * (s + t - 1) * vmA x by linarith)
  have L10 := jrI_lt F hRA hd ht0 4 6 0 0 0 0 0 1 h4 h6 (jc_lp3 (by ring) (by ring) (by linarith only [hf6]))
  have L12 := jrI_lt F hRA hd ht0 4 3 0 0 0 0 1 0 h4 h3 (jc_lp1 (by linarith only [hB]))
  have L13 := jrI_lt F hRA hd ht0 4 5 0 0 0 ((s + t - 1) / t) (1 / t) 0 h4 h5' (jc_lp1 pi5t)
  have L14 := jrI_lt F hRA hd ht0 4 2 0 0 0 (vmAl x) (vmBe x) (vmGa x) h4 h2 (jc_lp1 (by linarith))
  have L02 := jrI_lt F hRA hd ht0 6 3 0 0 1 0 1 0 h6 h3 (jc_lp1 (by linarith))
  have L03 := jrI_lt F hRA hd ht0 6 5 0 0 1 ((s + t - 1) / t) (1 / t) 0 h6 h5' (jc_lp1 pi5t)
  have L04 := jrI_lt F hRA hd ht0 6 2 0 0 1 (vmAl x) (vmBe x) (vmGa x) h6 h2 (jc_lp1 (by linarith))
  rcases hfail with hf | ⟨ht1, hf⟩
  · have G := jrI_G2 ht0 hA hbe hs1 hD hP hf
    refine jr_rankG2 _ L10 L12 L13 L14 L02 L03 L04 ?_
    refine jrI_lt F hRA hd ht0 2 5 (vmAl x) (vmBe x) (vmGa x) ((s + t - 1) / t) (1 / t) 0 h2 h5' ?_
    have e1 : (1 / t * vmB x - (1 - s) * ((s + t - 1) / t) * vmA x) - (vmBe x * vmB x - (1 - s) * vmAl x * vmA x)
        = ((1 - t * vmBe x) * vmB x + (1 - s) * vmA x * (t * vmAl x - (s + t - 1))) / t := by
      field_simp; ring
    have e2 : -((s + t - 1) / t * vmA x) - -(vmAl x * vmA x) = (vmA x * (t * vmAl x - (s + t - 1))) / t := by
      field_simp; ring
    rw [e1, e2]
    rcases G with G | ⟨G0, G1 | G1⟩
    · exact Or.inl (div_pos G ht0)
    · exact Or.inr ⟨by rw [G0, zero_div], Or.inl (div_pos G1 ht0)⟩
    · exact absurd G1 (by simp)
  · have G := jrI_G3 hA hbe hs1 ht1 hP hf
    refine jr_rankG3 _ L10 L12 L13 L14 L02 L03 L04 ?_
    refine jrI_lt F hRA hd ht0 3 5 0 1 0 ((s + t - 1) / t) (1 / t) 0 h3 h5' (jc_lp1 ?_)
    exact jrI_posdiv ht0 (X := (1 - t) * vmB x - (1 - s) * (s + t - 1) * vmA x) (by field_simp; ring) (by linarith)

private theorem j0pI_hbt (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (hT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) : 1 < t * vmBe x := by
  by_contra h
  exact hT (Or.inr (j0pI_tiltm F hRA hd ht0 hst hD hs1 hnH (Or.inl (not_lt.1 h))))

private theorem j0pI_hE53 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (hT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) :
    t < 1 → (1 - t) * vmAl x < (s + t - 1) * vmBe x := by
  intro ht1
  by_contra h
  exact hT (Or.inr (j0pI_tiltm F hRA hd ht0 hst hD hs1 hnH (Or.inr ⟨ht1, not_lt.1 h⟩)))

end Minimality.T24.OSpec

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.ViewCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### the cell C25346 (view `-u`, rim 2 5 3 4 6) -/

section C
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

/-- Cell C25346, general form (facets 0, 1 and the tie `3 4` comparison are not needed). -/
private theorem j0pc_C25346_gen (hu6 : ⟪u, x 6 - x 4⟫ = 0) (dA : 0 < ⟪u, x 0 - x 4⟫) (dB : ⟪u, x 3 - x 4⟫ < 0)
    (f2 : 0 < ⟪F.N 2, u⟫) (f5 : 0 < ⟪F.N 5, u⟫)
    (f6 : ⟪F.N 6, u⟫ < 0) (f7 : ⟪F.N 7, u⟫ < 0)
    (z62 : 0 < ⟪u, x 6 - x 2⟫) (z25 : 0 < ⟪u, x 2 - x 5⟫) (z53 : ⟪u, x 3 - x 5⟫ < 0) : Gen.LexAny F := by
  have g2 : ⟪F.N 2, -u⟫ < 0 := by rw [inner_neg_right]; linarith
  have g3 : ⟪F.N 3, -u⟫ = 0 := by rw [inner_neg_right, pj0_f3 F hc hRA hdec u hu6, neg_zero]
  have g4 : ⟪F.N 4, -u⟫ < 0 := by rw [inner_neg_right]; linarith [pj0_f4 F hc hRA hdec u hu6 dB]
  have g5 : ⟪F.N 5, -u⟫ < 0 := by rw [inner_neg_right]; linarith
  have g6 : 0 < ⟪F.N 6, -u⟫ := by rw [inner_neg_right]; linarith
  have g7 : 0 < ⟪F.N 7, -u⟫ := by rw [inner_neg_right]; linarith
  have g8 : 0 < ⟪F.N 8, -u⟫ := by rw [inner_neg_right]; linarith [pj0_f8 F hc hRA hdec u hu6 dA]
  have c62 : ⟪-u, x 6 - x 2⟫ < 0 := by rw [inner_neg_left]; linarith
  have c25 : ⟪-u, x 2 - x 5⟫ < 0 := by rw [inner_neg_left]; linarith
  have c53 : ⟪-u, x 5 - x 3⟫ < 0 := by
    rw [inner_neg_left, show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_right]; linarith
  have c64 : ⟪-u, x 6 - x 4⟫ = 0 := by rw [inner_neg_left, hu6, neg_zero]
  exact lexAny_of_cells F pj0L (fun _ => -u)
    [[[(2,0,.neg)]],[[(3,0,.zero)]],[[(4,0,.neg)]],[[(5,0,.neg)]],[[(6,0,.pos)]],[[(7,0,.pos)]],[[(8,0,.pos)]]]
    ⟨g2, g3, g4, g5, g6, g7, g8⟩
    [[(6,2,0,.neg)],[(2,5,0,.neg)],[(5,3,0,.neg)],[(6,4,0,.zero)]]
    ⟨pl_cmp 6 2 (-u) c62, pl_cmp 2 5 (-u) c25, pl_cmp 5 3 (-u) c53, pl_cmp' 6 4 (-u) c64⟩ [] trivial [] trivial
    (by decide)

end C

/-! ### depth conditions at `u w` -/

private theorem j0dispI_z62 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ) :
    0 < ⟪(vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4), x 6 - x 2⟫ ↔ vmAl x < w * vmBe x := by
  change 0 < ⟪j0u x w, x 6 - x 2⟫ ↔ _
  rw [show x 6 - x 2 = (x 6 - x 4) - (x 2 - x 4) by abel, inner_sub_right, j0u_e6 hRA hd, j0u_e2 F]
  constructor <;> intro h <;> linarith

private theorem j0dispI_z25 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (w : ℝ) :
    0 < ⟪(vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4), x 2 - x 5⟫ ↔
      w * (t * vmBe x - 1) < t * vmAl x - (s + t - 1) := by
  change 0 < ⟪j0u x w, x 2 - x 5⟫ ↔ _
  have h5 := j0u_e5 F hRA hd w
  have e2 := j0u_e2 F w
  have key : t * ⟪j0u x w, x 2 - x 5⟫ = t * vmAl x - t * w * vmBe x - ((s + t - 1) - w) := by
    rw [show x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) by abel, inner_sub_right, e2]
    linear_combination (-1) * h5
  rw [j0u_pos_iff _ _ ht0, mul_comm, key]
  constructor <;> intro h <;> linarith only [h]

private theorem j0dispI_z53 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (w : ℝ) :
    ⟪(vmA x)⁻¹ • (x 0 - x 4) - (w / vmB x) • (x 3 - x 4), x 3 - x 5⟫ < 0 ↔ (1 - t) * w < s + t - 1 := by
  change ⟪j0u x w, x 3 - x 5⟫ < 0 ↔ _
  have h5 := j0u_e5 F hRA hd w
  have eB := j0u_eB F hRA w
  have key : t * ⟪j0u x w, x 3 - x 5⟫ = -(t * w) - ((s + t - 1) - w) := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_right, eB]
    linear_combination (-1) * h5
  rw [j0u_neg_iff _ _ ht0, mul_comm, key]
  constructor <;> intro h <;> linarith only [h]

/-- The explicit-view cell theorem, regime I (extra hypothesis `h4`, as in `j0disp_cell`). -/
private theorem j0dispI_cell (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) {w : ℝ} (hw : 0 < w)
    (h2 : w * (1 - s) * vmA x < vmB x) (hf6 : (t - 1) * vmB x < (s + t - 1) * vmA x * w)
    (hbg : 1 ≤ vmBe x + vmGa x)
    (hp : vmAl x < w * vmBe x) (hq : w * (t * vmBe x - 1) < t * vmAl x - (s + t - 1))
    (h53 : (1 - t) * w < s + t - 1) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have f2 := (j0disp_f2_gen F hd w).2 h2
  exact j0pc_C25346_gen F hc hRA.2.2 hd (j0u x w) (j0u_e6 hRA hd w)
    (by rw [j0u_eA F hRA]; exact one_pos) (by obtain ⟨-, hB, -⟩ := vm_ABC_pos F; rw [j0u_eB F hRA]; linarith)
    f2 (j0disp_f5_gen F hd ht0 h4 h5 hcor hw f2)
    ((j0disp_f6_gen F hd (by linarith)).2 hf6) (j0disp_f7_gen F hRA hd hw hbg)
    ((j0dispI_z62 F hRA hd w).2 hp) ((j0dispI_z25 F hRA hd ht0 w).2 hq) ((j0dispI_z53 F hRA hd ht0 w).2 h53)

/-! ### failure implications -/

private theorem j0dispI_D05_hyps (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hbt : 1 < t * vmBe x) (hs1 : s < 1)
    (hfail : vmBe x * vmB x < (1 - s) * vmAl x * vmA x) :
    a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧
      vmBe x * vmB x < (1 - s) * vmAl x * vmA x := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  have h1s : 0 < 1 - s := by linarith
  have hn2 : a131nC2 x s < 0 := by
    unfold a131nC2
    linarith only [mul_pos h1s hbe, hD, hbt]
  refine ⟨hn2, ?_, hfail⟩
  unfold a131nC2 at hn2
  linarith only [mul_pos h1s hga, mul_pos h1s hs, hs, hD, hbt, h1s, hga]

private theorem j0dispI_D35p_hyps (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hbt : 1 < t * vmBe x) (ht1 : 1 < t)
    (hfail : vmB x * (t * vmBe x - 1) * (t - 1) ≥ (s + t - 1) * vmA x * (t * vmAl x - (s + t - 1))) :
    a131nC6 x s t < 0 ∧ (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hm : 0 < s + t - 1 := by linarith
  have hq : 0 < t * vmBe x - 1 := by linarith
  refine ⟨?_, ?_⟩
  · unfold a131nC6
    have h1 : (t - 1) * ((s + t - 1) * vmBe x) < (t - 1) * vmAl x :=
      mul_lt_mul_of_pos_left hD (by linarith)
    linarith only [mul_pos hm (sub_pos.2 hbt), h1, hm, hbt]
  · have h1 : vmBe x * (t * vmAl x - (s + t - 1)) > vmAl x * (t * vmBe x - 1) := by linarith only [hD]
    have hmA : 0 < (s + t - 1) * vmA x := mul_pos hm hA
    have h2 : ((s + t - 1) * vmA x) * (vmAl x * (t * vmBe x - 1)) <
        ((s + t - 1) * vmA x) * (vmBe x * (t * vmAl x - (s + t - 1))) := mul_lt_mul_of_pos_left h1 hmA
    have h3 : (s + t - 1) * vmAl x * vmA x * (t * vmBe x - 1) < (t - 1) * vmBe x * vmB x * (t * vmBe x - 1) := by
      linarith only [mul_le_mul_of_nonneg_left hfail hbe.le, h2, hfail, hbe]
    exact lt_of_mul_lt_mul_right h3 hq.le

/-! ### existence of the view parameter, regime I -/

private theorem j0wI_exists {A B al be s t : ℝ} (hA : 0 < A) (hB : 0 < B) (hal : 0 < al) (hbe : 0 < be)
    (hs : 0 < s) (ht0 : 0 < t) (hm : 0 < s + t - 1) (htb : 1 < t * be) (hD : (s + t - 1) * be < al)
    (hP2 : s < 1 → (1 - s) * al * A < be * B) (hE : t < 1 → (1 - t) * al < (s + t - 1) * be)
    (hF6 : 1 < t → (t - 1) * B * (t * be - 1) < (s + t - 1) * A * (t * al - (s + t - 1))) :
    ∃ w : ℝ, 0 < w ∧ w * (1 - s) * A < B ∧ (t - 1) * B < (s + t - 1) * A * w ∧ al < w * be ∧
      w * (t * be - 1) < t * al - (s + t - 1) ∧ (1 - t) * w < s + t - 1 := by
  have htb' : 0 < t * be - 1 := by linarith
  have hmA : 0 < (s + t - 1) * A := mul_pos hm hA
  have hwp : 0 < al / be := div_pos hal hbe
  set lo := max (al / be) ((t - 1) * B / ((s + t - 1) * A)) with hlo
  have hlop : al / be ≤ lo := le_max_left _ _
  have hlor : (t - 1) * B / ((s + t - 1) * A) ≤ lo := le_max_right _ _
  have hwq : (t * al - (s + t - 1)) / (t * be - 1) > al / be := by
    rw [gt_iff_lt, div_lt_div_iff₀ hbe htb']; linarith only [hD]
  have hlq : lo < (t * al - (s + t - 1)) / (t * be - 1) := by
    refine max_lt hwq ?_
    by_cases ht1 : 1 < t
    · rw [div_lt_div_iff₀ hmA htb']; have := hF6 ht1; linarith only [this]
    · have : (t - 1) * B / ((s + t - 1) * A) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hB, ht1]) hmA.le
      linarith
  have hlF : s < 1 → lo < B / ((1 - s) * A) := by
    intro h1
    have h1s : 0 < 1 - s := by linarith
    have hsA : 0 < (1 - s) * A := mul_pos h1s hA
    refine max_lt ?_ ?_
    · rw [div_lt_div_iff₀ hbe hsA]; have := hP2 h1; linarith only [this]
    · rw [div_lt_div_iff₀ hmA hsA]
      have : 0 < B * A * (s * t) := mul_pos (mul_pos hB hA) (mul_pos hs ht0)
      linarith only [this]
  have hlE : t < 1 → lo < (s + t - 1) / (1 - t) := by
    intro h1
    have h1t : 0 < 1 - t := by linarith
    refine max_lt ?_ ?_
    · rw [div_lt_div_iff₀ hbe h1t]; have := hE h1; linarith only [this]
    · have : (t - 1) * B / ((s + t - 1) * A) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hB, h1]) hmA.le
      have : 0 < (s + t - 1) / (1 - t) := div_pos hm h1t
      linarith
  have hU : ∃ U : ℝ, lo < U ∧ U ≤ (t * al - (s + t - 1)) / (t * be - 1) ∧
      (s < 1 → U ≤ B / ((1 - s) * A)) ∧ (t < 1 → U ≤ (s + t - 1) / (1 - t)) := by
    by_cases h1 : s < 1 <;> by_cases h2 : t < 1
    · exact ⟨min _ (min (B / ((1 - s) * A)) ((s + t - 1) / (1 - t))), lt_min hlq (lt_min (hlF h1) (hlE h2)),
        (min_le_left _ _), fun _ => (min_le_right _ _).trans (min_le_left _ _),
        fun _ => (min_le_right _ _).trans (min_le_right _ _)⟩
    · exact ⟨min _ (B / ((1 - s) * A)), lt_min hlq (hlF h1), min_le_left _ _, fun _ => min_le_right _ _,
        fun h => absurd h h2⟩
    · exact ⟨min _ ((s + t - 1) / (1 - t)), lt_min hlq (hlE h2), min_le_left _ _, fun h => absurd h h1,
        fun _ => min_le_right _ _⟩
    · exact ⟨_, hlq, le_refl _, fun h => absurd h h1, fun h => absurd h h2⟩
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ := hU
  have hlo0 : 0 < lo := lt_of_lt_of_le hwp hlop
  refine ⟨(lo + U) / 2, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h1 : s < 1
    · have h1s : 0 < 1 - s := by linarith
      have hsA : 0 < (1 - s) * A := mul_pos h1s hA
      have : (lo + U) / 2 < B / ((1 - s) * A) := by linarith [hU3 h1]
      have := (lt_div_iff₀ hsA).1 this
      nlinarith only [this]
    · have h0 : 0 ≤ (lo + U) / 2 := by linarith
      nlinarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 (not_lt.1 h1))) hA.le, hB, h0, h1,
        hA]
  · have : (t - 1) * B / ((s + t - 1) * A) < (lo + U) / 2 := by linarith
    have := (div_lt_iff₀ hmA).1 this
    nlinarith only [this]
  · have : al / be < (lo + U) / 2 := by linarith
    have := (div_lt_iff₀ hbe).1 this
    linarith
  · have : (lo + U) / 2 < (t * al - (s + t - 1)) / (t * be - 1) := by linarith
    have := (lt_div_iff₀ htb').1 this
    linarith only [this]
  · by_cases h2 : t < 1
    · have h1t : 0 < 1 - t := by linarith
      have : (lo + U) / 2 < (s + t - 1) / (1 - t) := by linarith [hU4 h2]
      have := (lt_div_iff₀ h1t).1 this
      linarith only [this]
    · have : 0 < (lo + U) / 2 := by linarith
      nlinarith only [not_lt.1 h2, hm, hwp, h2, hlop, hU1]

/-! ### the regime I dispatch -/

private theorem j0dispI (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hbt : 1 < t * vmBe x)
    (hE53 : t < 1 → (1 - t) * vmAl x < (s + t - 1) * vmBe x)
    (hnotieI : s < 1 → (1 - s) * vmAl x * vmA x ≠ vmBe x * vmB x) (hR : J0AsmRestI F s t) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA.2.2 hd
  have hbe := j0la_beta_pos F hc hRA.2.2 hd
  have hga := j0lc_ga_pos F hc hRA.2.2 hd
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hR
  have hbg : 1 ≤ vmBe x + vmGa x := by
    by_cases ht1 : 1 < t
    · exact (c4 ht1).le
    · have : t ≤ 1 := not_lt.1 ht1
      nlinarith only [hbt, ht1, ht0, hga]
  have hP2 : s < 1 → (1 - s) * vmAl x * vmA x < vmBe x * vmB x := by
    intro h1
    by_contra h
    have hlt : vmBe x * vmB x < (1 - s) * vmAl x * vmA x :=
      lt_of_le_of_ne (not_lt.1 h) (hnotieI h1).symm
    exact (c6 h1).2.2.2 (j0dispI_D05_hyps F hRA hd hs hD hbt h1 hlt)
  have hF6 : 1 < t → (t - 1) * vmB x * (t * vmBe x - 1) <
      (s + t - 1) * vmA x * (t * vmAl x - (s + t - 1)) := by
    intro ht1
    by_contra h
    have hf : vmB x * (t * vmBe x - 1) * (t - 1) ≥ (s + t - 1) * vmA x * (t * vmAl x - (s + t - 1)) := by
      push Not at h; linarith
    obtain ⟨n6, hz⟩ := j0dispI_D35p_hyps F hRA hd hs hD hbt ht1 hf
    exact c14 ⟨hcor, ht1, n6, hz⟩
  obtain ⟨w, hw, h2, hf6, hp, hq, h53⟩ := j0wI_exists hA hB hal hbe hs ht0 hm hbt hD hP2 hE53 hF6
  exact j0dispI_cell F hRA hd ht0 hst h4 h5 hcor hw h2 hf6 hbg hp hq h53

end Minimality.T24.OSpec

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- **Regime I closure** from the residue hypotheses and the two piece negations (`kOm < 0` gives `Delta_2 > 0`). -/
theorem j0I_close (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hK : kOm x < 0) (hs1 : s ≤ 1)
    (hnH : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (hT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) (hR : J0AsmRestI F s t) : Gen.LexAny F := by
  have hD := j0w_delta_pos F hRA hd ht0 hK
  exact j0dispI F hRA hd hs ht0 hst h4 h5 hcor hD (j0pI_hbt F hRA hd ht0 hst hD hs1 hnH hT)
    (j0pI_hE53 F hRA hd ht0 hst hD hs1 hnH hT)
    (fun h1 e => j0pI_noTie F hRA hd ht0 hnH h1 e.symm) hR

/-- The same, reading the piece negations from `ResJ0aF` (as in `j0resA_to41`). -/
theorem j0I_close_res (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (p : ResJ0aF F s) (hR : J0AsmRestI F s t) : Gen.LexAny F :=
  j0I_close F hRA hd hs ht0 hst h4 h5 hcor p.1.1.1.1.1 p.1.1.1.1.2.1 p.1.1.1.1.2.2.1 p.1.1.2 hR

/-! ### regime IV piece facts -/

private theorem j0pIV_hi (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hnH : min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫) :
    (t - 1) * vmBe x * vmB x < (s + t - 1) * vmAl x * vmA x ∨ (s + t - 1) ^ 2 * vmA x < (t - 1) * vmB x := by
  have hd3 : x 3 - x 5 = (-((s + t - 1) / t)) • (x 0 - x 4) + (1 - 1 / t) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, jc_x5 ht0 hd]; module
  have e : ∀ v : Fin 7, ⟪x v, x 3 - x 5⟫ = ⟪x 4, x 3 - x 5⟫ + ⟪x v - x 4, x 3 - x 5⟫ := by
    intro v; rw [← inner_add_left]; congr 1; abel
  have c6 : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by
    have := jrI_ip hRA hd 0 0 1 (-((s + t - 1) / t)) (1 - 1 / t) 0
    have l : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by module
    rw [← hd3, ← l] at this
    rw [this]; ring
  have c2 : ⟪x 2 - x 4, x 3 - x 5⟫ = ((t - 1) * vmBe x * vmB x - (s + t - 1) * vmAl x * vmA x) / t := by
    rw [hd3, jc_x2 F hRA hd, jrI_ip hRA hd]; field_simp; ring
  have c5 : ⟪x 5 - x 4, x 3 - x 5⟫ = ((t - 1) * vmB x - (s + t - 1) ^ 2 * vmA x) / t ^ 2 := by
    have := jrI_ip hRA hd ((s + t - 1) / t) (1 / t) 0 (-((s + t - 1) / t)) (1 - 1 / t) 0
    have l : x 5 - x 4 = ((s + t - 1) / t) • (x 0 - x 4) + (1 / t) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
      rw [jc_x5 ht0 hd]; module
    rw [← hd3, ← l] at this
    rw [this]; field_simp; ring
  rw [e 6, e 2, e 5, c6, c2, c5] at hnH
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have a1 : 0 ≤ ((t - 1) * vmBe x * vmB x - (s + t - 1) * vmAl x * vmA x) / t :=
    div_nonneg (by linarith) ht0.le
  have a2 : ((t - 1) * vmB x - (s + t - 1) ^ 2 * vmA x) / t ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [min_eq_right (by linarith only [a1, a2]), max_eq_left (by linarith only [a1, a2])] at hnH
  linarith

theorem j0pIV_noTie (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x)
    (hnH : min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫) :
    (s + t - 1) * vmAl x * vmA x ≠ (t - 1) * vmBe x * vmB x := by
  intro h
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have hbe := j0la_beta_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd
  have hm : 0 < s + t - 1 := by linarith
  rcases j0pIV_hi F hRA hd ht0 hnH with h1 | h1
  · linarith
  · have : 0 < (s + t - 1) * vmA x * ((s + t - 1) * vmBe x - vmAl x) :=
      mul_pos (mul_pos hm hA) (by linarith)
    linarith only [mul_pos hbe (sub_pos.2 h1), h, this, hbe, h1]

end Minimality.T24.OSpec
