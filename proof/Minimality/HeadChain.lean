module

public import Minimality.HeadAltitude

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# s610: head closers R78 and R76 (REPORT607 / A295 Lemma A, Lemma B)

`R78`: view `u0 = x3 - x6`, rim `c01234 = (0,1,2,3,4)`, `U = {0,3,6}`, `Dn = {1,4,5,7,8}`, needs `Yf x 3 2 ≤ 1`
(`= b3 (x ∘ pi24) ≤ 1`).  `R76`: view `u0 = x3 - x2`, rim `(0,1,6,3,5)`, `U = {1,3,8}`,
`Dn = {0,2,5,6,7}`, needs `Yf x 3 1 ≤ 1` (`= b3 x ≤ 1`).  No `Facts` / `s`, `t` needed.
-/

namespace Minimality.HeadChain

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.LexCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.TailR0Walls
  Minimality.HeadAltitude

variable {x : Fin 7 → ℝ³}

/-! ### 1. Lemma B: monotone-chain robust unimodality of a 5-cycle -/

/-- The five sufficient order conditions M1-M5 (A295 Lemma B) on `k0..k4`, base value `k1`. -/
def Chain5 (k0 k1 k2 k3 k4 : ℝ) : Prop :=
  (k3 < k2 ∧ k2 < k1 ∧ k1 < k0) ∨ (k2 < k1 ∧ k1 < k0 ∧ k0 < k4) ∨
  (k4 < k0 ∧ k0 < k1 ∧ k1 < k2) ∨ (k0 < k1 ∧ k1 < k2 ∧ k2 < k3) ∨
  (k1 < k0 ∧ k0 < k4 ∧ k1 < k2 ∧ k2 < k3) ∨
  (k1 < k0 ∧ k0 < k4 ∧ k4 < k3 ∧ k3 < k2) ∨ (k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 < k0)

theorem robUni5_of_chain (k : ZMod 5 → ℝ) (h : Chain5 (k 0) (k 1) (k 2) (k 3) (k 4)) :
    RobUni k := by
  intro B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
  obtain ⟨t11, t12, t13, t14, t21, t22, t23, t24, t31, t32, t33, t34, t41, t42, t43, t44⟩ :=
    z5_table
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  unfold Chain5 at h
  rcases z5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, t11, t12, t13, t14, t21, t22, t23, t24,
    t31, t32, t33, t34, t41, t42, t43, t44] at e1 e2 e3 e4 <;>
  rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ |
    ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> linarith

/-! ### 2. Incidence sign lemmas -/

theorem ip_neg (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∉ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; linarith [F.neg t i hi]

theorem ip_pos (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; linarith [F.neg t j hj]

theorem ip_zero (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; ring

theorem lp_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 < b) : h21b_LP a b := by
  rcases ha.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, hb h.symm⟩

/-- Generic closer on a 5-cycle: lex facings of `u0` (tilt `v`) and robust depths at `u0`. -/
theorem closer5 (F : S0xFac 9 s0x_S24 x) {c : ZMod 5 → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) {u0 v : ℝ³}
    (hU : ∀ t ∈ U, h21b_LP ⟪F.N t, u0⟫ ⟪F.N t, v⟫)
    (hD : ∀ t ∈ Dn, h21b_LP (-⟪F.N t, u0⟫) (-⟪F.N t, v⟫))
    (hR : RobUni (fun i => ⟪x (c i), u0⟫)) : IsRupert (univ.image x) := by
  obtain ⟨a, ha⟩ := exists_cellAt_of_lex hU hD
  have hu : CellLe F U Dn u0 := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases hU t ht with h | ⟨h, _⟩
      · exact h.le
      · exact h.ge
    · rcases hD t ht with h | ⟨h, _⟩
      · linarith
      · linarith
  exact isRupert_of_closedCell (by norm_num) F (inj_of_fac24 F) hc hcyc ha hu hR

/-! ### 3. R78 -/

def cR78 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def U78 : Finset (Fin 9) := {0, 3, 6}
def D78 : Finset (Fin 9) := {1, 4, 5, 7, 8}

theorem inj_cR78 : Function.Injective cR78 := by intro a b h; revert a b h; decide
theorem cyc_R78 : S0xCycUD s0x_S24 cR78 U78 D78 := by decide

/-- Lemma A (head): `F0 (x3 - x6) = (1 - r) (-F0 x6)`. -/
theorem f0_x3_x6 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, x 3 - x 6⟫ = (Yf x 3 2 - 1) * F.f 0 (x 6) := by
  have e := fac_eval_Yf F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
  rw [F.inner_sub]; linear_combination e

theorem lex78 (F : S0xFac 9 s0x_S24 x) (hr : Yf x 3 2 ≤ 1) :
    (∀ t ∈ U78, h21b_LP ⟪F.N t, x 3 - x 6⟫ ⟪F.N t, x 1 - x 6⟫) ∧
    (∀ t ∈ D78, h21b_LP (-⟪F.N t, x 3 - x 6⟫) (-⟪F.N t, x 1 - x 6⟫)) := by
  constructor
  · intro t ht
    simp only [U78, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine lp_of_le ?_ ?_
      · rw [f0_x3_x6]; nlinarith [F.neg 0 6 (by decide)]
      · intro h0
        have := ip_pos F (t := 0) (i := 1) (j := 6) (by decide) (by decide)
        exact this
    · exact Or.inl (ip_pos F (by decide) (by decide))
    · exact Or.inl (ip_pos F (by decide) (by decide))
  · intro t ht
    simp only [D78, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith [ip_neg F (t := 1) (i := 3) (j := 6) (by decide) (by decide)])
    · exact Or.inl (by linarith [ip_neg F (t := 4) (i := 3) (j := 6) (by decide) (by decide)])
    · exact Or.inl (by linarith [ip_neg F (t := 5) (i := 3) (j := 6) (by decide) (by decide)])
    · refine Or.inr ⟨by rw [ip_zero F (t := 7) (i := 3) (j := 6) (by decide) (by decide)]; simp, ?_⟩
      linarith [ip_neg F (t := 7) (i := 1) (j := 6) (by decide) (by decide)]
    · refine Or.inr ⟨by rw [ip_zero F (t := 8) (i := 3) (j := 6) (by decide) (by decide)]; simp, ?_⟩
      linarith [ip_neg F (t := 8) (i := 1) (j := 6) (by decide) (by decide)]

/-- **R78**: `r ≤ 1` (`r = Yf x 3 2 = b3 (x ∘ pi24)`) and robustly unimodal depths of the rim
`(x0, x1, x2, x3, x4)` along `u0 = x3 - x6` give Rupert. -/
theorem isRupert_R78 (F : S0xFac 9 s0x_S24 x) (hr : Yf x 3 2 ≤ 1)
    (hR : RobUni (fun i : ZMod 5 => ⟪x (cR78 i), x 3 - x 6⟫)) : IsRupert (univ.image x) :=
  closer5 F inj_cR78 cyc_R78 (lex78 F hr).1 (lex78 F hr).2 hR

/-- **R78 with Lemma B's conditions** M1-M5 on the depths `⟪x j, x3 - x6⟫`, `j = 0..4`. -/
theorem isRupert_R78_chain (F : S0xFac 9 s0x_S24 x) (hr : Yf x 3 2 ≤ 1)
    (h : Chain5 ⟪x 0, x 3 - x 6⟫ ⟪x 1, x 3 - x 6⟫ ⟪x 2, x 3 - x 6⟫ ⟪x 3, x 3 - x 6⟫
      ⟪x 4, x 3 - x 6⟫) : IsRupert (univ.image x) :=
  isRupert_R78 F hr (robUni5_of_chain _ h)

/-! ### 4. R76 (mirror) -/

def cR76 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def U76 : Finset (Fin 9) := {1, 3, 8}
def D76 : Finset (Fin 9) := {0, 2, 5, 6, 7}

theorem inj_cR76 : Function.Injective cR76 := by intro a b h; revert a b h; decide
theorem cyc_R76 : S0xCycUD s0x_S24 cR76 U76 D76 := by decide

theorem f1_x3_x2 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 3 - x 2⟫ = (Yf x 3 1 - 1) * F.f 1 (x 2) := by
  have e := fac_eval_Yf F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e
  rw [F.inner_sub]; linear_combination e

theorem lex76 (F : S0xFac 9 s0x_S24 x) (hq : Yf x 3 1 ≤ 1) :
    (∀ t ∈ U76, h21b_LP ⟪F.N t, x 3 - x 2⟫ ⟪F.N t, x 1 - x 2⟫) ∧
    (∀ t ∈ D76, h21b_LP (-⟪F.N t, x 3 - x 2⟫) (-⟪F.N t, x 1 - x 2⟫)) := by
  constructor
  · intro t ht
    simp only [U76, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine lp_of_le ?_ ?_
      · rw [f1_x3_x2]; nlinarith [F.neg 1 2 (by decide)]
      · intro h0
        exact ip_pos F (t := 1) (i := 1) (j := 2) (by decide) (by decide)
    · exact Or.inl (ip_pos F (by decide) (by decide))
    · exact Or.inl (ip_pos F (by decide) (by decide))
  · intro t ht
    simp only [D76, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith [ip_neg F (t := 0) (i := 3) (j := 2) (by decide) (by decide)])
    · exact Or.inl (by linarith [ip_neg F (t := 2) (i := 3) (j := 2) (by decide) (by decide)])
    · exact Or.inl (by linarith [ip_neg F (t := 5) (i := 3) (j := 2) (by decide) (by decide)])
    · refine Or.inr ⟨by rw [ip_zero F (t := 6) (i := 3) (j := 2) (by decide) (by decide)]; simp, ?_⟩
      linarith [ip_neg F (t := 6) (i := 1) (j := 2) (by decide) (by decide)]
    · refine Or.inr ⟨by rw [ip_zero F (t := 7) (i := 3) (j := 2) (by decide) (by decide)]; simp, ?_⟩
      linarith [ip_neg F (t := 7) (i := 1) (j := 2) (by decide) (by decide)]

/-- **R76**: `q ≤ 1` (`q = Yf x 3 1 = b3 x`) and robustly unimodal depths of the rim
`(x0, x1, x6, x3, x5)` along `u0 = x3 - x2` give Rupert. -/
theorem isRupert_R76 (F : S0xFac 9 s0x_S24 x) (hq : Yf x 3 1 ≤ 1)
    (hR : RobUni (fun i : ZMod 5 => ⟪x (cR76 i), x 3 - x 2⟫)) : IsRupert (univ.image x) :=
  closer5 F inj_cR76 cyc_R76 (lex76 F hq).1 (lex76 F hq).2 hR

/-- **R76 with Lemma B's conditions** on the depths `⟪x j, x3 - x2⟫`, `j = 0, 1, 6, 3, 5`. -/
theorem isRupert_R76_chain (F : S0xFac 9 s0x_S24 x) (hq : Yf x 3 1 ≤ 1)
    (h : Chain5 ⟪x 0, x 3 - x 2⟫ ⟪x 1, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫
      ⟪x 5, x 3 - x 2⟫) : IsRupert (univ.image x) :=
  isRupert_R76 F hq (robUni5_of_chain _ h)

end Minimality.HeadChain
