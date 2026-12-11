module

public import Minimality.SeamGe
public import Minimality.FaceCircleClosed

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge

namespace Minimality.SeamGeFCC

/-! ### Generic pieces -/

theorem inner_eq_of_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b : Fin 7}
    (ha : a ∈ s0x_S24 f) (hb : b ∈ s0x_S24 f) : ⟪F.N f, x a⟫ = ⟪F.N f, x b⟫ := by
  have := F.inner_sub f a b
  rw [inner_sub_right, F.zero f a ha, F.zero f b hb] at this
  linarith

theorem ne_zero_of_vert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {p v : Fin 7}
    (hp : p ∈ s0x_S24 f) (hv : v ∉ s0x_S24 f) : F.N f ≠ 0 := by
  intro h0
  have hb := F.inner_sub f p v
  rw [h0, F.zero f p hp] at hb
  have := F.neg f v hv
  simp at hb
  linarith


theorem zmod5_tab :
    ((0 : ZMod 5) + 1 = 1 ∧ (0 : ZMod 5) + 2 = 2 ∧ (0 : ZMod 5) + 3 = 3 ∧ (0 : ZMod 5) + 4 = 4) ∧
    ((1 : ZMod 5) + 1 = 2 ∧ (1 : ZMod 5) + 2 = 3 ∧ (1 : ZMod 5) + 3 = 4 ∧ (1 : ZMod 5) + 4 = 0) ∧
    ((2 : ZMod 5) + 1 = 3 ∧ (2 : ZMod 5) + 2 = 4 ∧ (2 : ZMod 5) + 3 = 0 ∧ (2 : ZMod 5) + 4 = 1) ∧
    ((3 : ZMod 5) + 1 = 4 ∧ (3 : ZMod 5) + 2 = 0 ∧ (3 : ZMod 5) + 3 = 1 ∧ (3 : ZMod 5) + 4 = 2) ∧
    ((4 : ZMod 5) + 1 = 0 ∧ (4 : ZMod 5) + 2 = 1 ∧ (4 : ZMod 5) + 3 = 2 ∧ (4 : ZMod 5) + 4 = 3) := by
  decide

theorem zmod4_tab :
    ((0 : ZMod 4) + 1 = 1 ∧ (0 : ZMod 4) + 2 = 2 ∧ (0 : ZMod 4) + 3 = 3) ∧
    ((1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 3 = 0) ∧
    ((2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) + 3 = 1) ∧
    ((3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 3 = 2) := by
  decide

set_option hygiene false in
macro "rob5_tac" : tactic => `(tactic| (
  intro B b c d hb hbc hcd hdk
  have hb5 : b < 5 := by omega
  have hc5 : c < 5 := by omega
  have hd5 : d < 5 := by omega
  have hB : ∀ B : ZMod 5, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by decide
  obtain ⟨⟨a01, a02, a03, a04⟩, ⟨a11, a12, a13, a14⟩, ⟨a21, a22, a23, a24⟩, ⟨a31, a32, a33, a34⟩,
    ⟨a41, a42, a43, a44⟩⟩ := zmod5_tab
  rcases hB B with rfl | rfl | rfl | rfl | rfl <;>
  · interval_cases b <;> interval_cases c <;> interval_cases d <;>
    · simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
        a24, a31, a32, a33, a34, a41, a42, a43, a44]
      rintro ⟨h1, h2, h3, h4⟩
      linarith))

set_option hygiene false in
macro "rob4_tac" : tactic => `(tactic| (
  intro B b c d hb hbc hcd hdk
  have hb5 : b < 4 := by omega
  have hc5 : c < 4 := by omega
  have hB : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by decide
  obtain ⟨⟨a01, a02, a03⟩, ⟨a11, a12, a13⟩, ⟨a21, a22, a23⟩, ⟨a31, a32, a33⟩⟩ := zmod4_tab
  rcases hB B with rfl | rfl | rfl | rfl <;>
  · interval_cases b <;> interval_cases c <;> interval_cases d <;>
    · simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a11, a12, a13, a21, a22, a23,
        a31, a32, a33]
      rintro ⟨h1, h2, h3, h4⟩
      linarith))

/-- rim `0 4 6 2 5`: `z4 < z0 < z1 < z2`, `z3` free. -/
theorem robA (z : ZMod 5 → ℝ) (h1 : z 4 < z 0) (h2 : z 0 < z 1) (h3 : z 1 < z 2) : RobUni z := by
  rob5_tac

/-- rim `0 4 6 2 5`: `z0 > z1 > z2`, `z4 > z3`, rest free. -/
theorem robB (z : ZMod 5 → ℝ) (h1 : z 1 < z 0) (h2 : z 2 < z 1) (h3 : z 3 < z 4) : RobUni z := by
  rob5_tac

/-- rim `1 2 3 4 6`: `z0 > z4`, `z1 > z2`, `z4 > z3`. -/
theorem robE1 (z : ZMod 5 → ℝ) (h1 : z 4 < z 0) (h2 : z 2 < z 1) (h3 : z 3 < z 4) : RobUni z := by
  rob5_tac

/-- rim `0 2 6 4`: `z3 < z0`, `z2 < z3`. -/
theorem robC (z : ZMod 4 → ℝ) (h1 : z 3 < z 0) (h2 : z 2 < z 3) : RobUni z := by
  rob4_tac

theorem fcc24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {c : ZMod k → Fin 7} (hc : Function.Injective c) {U Dn : Finset (Fin 9)}
    (hcyc : S0xCycUD s0x_S24 c U Dn) {f : Fin 9} (hf : (f ∈ U ∧ f ∉ Dn) ∨ (f ∈ Dn ∧ f ∉ U))
    {p v : Fin 7} (hp : p ∈ s0x_S24 f) (hv : v ∉ s0x_S24 f) {u : ℝ³} (hf0 : ⟪F.N f, u⟫ = 0)
    (hU : ∀ t ∈ U, t ≠ f → 0 < ⟪F.N t, u⟫) (hD : ∀ t ∈ Dn, t ≠ f → ⟪F.N t, u⟫ < 0)
    (hR : RobUni (fun i => ⟪x (c i), u⟫)) : IsRupert (Finset.univ.image x) :=
  isRupert_faceCircleClosed hk F (EdgeViewLink.inj_of_fac24 F) hc hcyc hf (ne_zero_of_vert F hp hv)
    hf0 hU hD hR

set_option hygiene false in
macro "cases9" : tactic => `(tactic| (
  intro t ht htf
  fin_cases t <;> first | (simp at ht; done) | exact absurd rfl htf | assumption))

/-! ### E0-A: facet `236`, `u0 = x2 + x6 - 2 x3`, rim `0 4 6 2 5` -/

def uA (x : Fin 7 → ℝ³) : ℝ³ := (x 2 - x 3) + (x 6 - x 3)
def cA : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem cinjA : Function.Injective cA := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp [cA] at h)
theorem cycA : S0xCycUD s0x_S24 cA {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide +kernel

theorem isRupert_seamGe_E0A {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, uA x⟫) (h1 : 0 < ⟪F.N 1, uA x⟫) (h2 : 0 < ⟪F.N 2, uA x⟫)
    (h3 : ⟪F.N 3, uA x⟫ < 0) (h4 : 0 < ⟪F.N 4, uA x⟫) (h5 : 0 < ⟪F.N 5, uA x⟫)
    (h6 : ⟪F.N 6, uA x⟫ < 0) (h8 : ⟪F.N 8, uA x⟫ < 0)
    (f05 : 0 < ⟪x 0 - x 5, uA x⟫) (f40 : 0 < ⟪x 4 - x 0, uA x⟫) (f64 : 0 < ⟪x 6 - x 4, uA x⟫) :
    IsRupert (Finset.univ.image x) := by
  refine fcc24 F (by norm_num) cinjA cycA (f := 7) (Or.inr ⟨by decide, by decide⟩)
    (p := 2) (v := 0) (by decide) (by decide) ?_ (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h4, h5]) (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [h3, h6, absurd rfl htf, h8]) ?_
  · simp only [uA, inner_add_right, inner_sub_right]
    linarith [inner_eq_of_mem F (f := 7) (a := 2) (b := 3) (by decide) (by decide),
      inner_eq_of_mem F (f := 7) (a := 6) (b := 3) (by decide) (by decide)]
  · simp only [inner_sub_left] at f05 f40 f64
    exact robA _ (by simp [cA]; linarith) (by simp [cA]; linarith) (by simp [cA]; linarith)

/-! ### E0-B: quad `0345`, `u0 = 2 x0 - x3 - x5`, rim `0 4 6 2 5` -/

def uB (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 3) + (x 0 - x 5)

theorem isRupert_seamGe_E0B {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, uB x⟫) (h1 : 0 < ⟪F.N 1, uB x⟫) (h2 : 0 < ⟪F.N 2, uB x⟫)
    (h4 : 0 < ⟪F.N 4, uB x⟫) (h5 : 0 < ⟪F.N 5, uB x⟫)
    (h6 : ⟪F.N 6, uB x⟫ < 0) (h7 : ⟪F.N 7, uB x⟫ < 0) (h8 : ⟪F.N 8, uB x⟫ < 0)
    (f04 : 0 < ⟪x 0 - x 4, uB x⟫) (f46 : 0 < ⟪x 4 - x 6, uB x⟫) (f52 : 0 < ⟪x 5 - x 2, uB x⟫) :
    IsRupert (Finset.univ.image x) := by
  refine fcc24 F (by norm_num) cinjA cycA (f := 3) (Or.inr ⟨by decide, by decide⟩)
    (p := 0) (v := 1) (by decide) (by decide) ?_ (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h4, h5]) (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [absurd rfl htf, h6, h7, h8]) ?_
  · simp only [uB, inner_add_right, inner_sub_right]
    linarith [inner_eq_of_mem F (f := 3) (a := 0) (b := 3) (by decide) (by decide),
      inner_eq_of_mem F (f := 3) (a := 0) (b := 5) (by decide) (by decide)]
  · simp only [inner_sub_left] at f04 f46 f52
    exact robB _ (by simp [cA]; linarith) (by simp [cA]; linarith) (by simp [cA]; linarith)

/-! ### E0-C: facet `012`, `u0 = x0 + x2 - 2 x1`, rim `0 2 6 4` -/

def uC (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 1) + (x 2 - x 1)
def cC : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
theorem cinjC : Function.Injective cC := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp [cC] at h)
theorem cycC : S0xCycUD s0x_S24 cC {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel

theorem isRupert_seamGe_E0C {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h1 : ⟪F.N 1, uC x⟫ < 0) (h2 : 0 < ⟪F.N 2, uC x⟫) (h3 : 0 < ⟪F.N 3, uC x⟫)
    (h4 : ⟪F.N 4, uC x⟫ < 0) (h5 : ⟪F.N 5, uC x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, uC x⟫) (h7 : 0 < ⟪F.N 7, uC x⟫) (h8 : 0 < ⟪F.N 8, uC x⟫)
    (f04 : 0 < ⟪x 0 - x 4, uC x⟫) (f46 : 0 < ⟪x 4 - x 6, uC x⟫) :
    IsRupert (Finset.univ.image x) := by
  refine fcc24 F (by norm_num) cinjC cycC (f := 0) (Or.inr ⟨by decide, by decide⟩)
    (p := 0) (v := 3) (by decide) (by decide) ?_ (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [h2, h3, h6, h7, h8]) (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [absurd rfl htf, h1, h4, h5]) ?_
  · simp only [uC, inner_add_right, inner_sub_right]
    linarith [inner_eq_of_mem F (f := 0) (a := 0) (b := 1) (by decide) (by decide),
      inner_eq_of_mem F (f := 0) (a := 2) (b := 1) (by decide) (by decide)]
  · simp only [inner_sub_left] at f04 f46
    exact robC _ (by simp [cC]; linarith) (by simp [cC]; linarith)

/-! ### E1: quad `0345`, `u0 = (x0 - x3) - (x4 - x5)`, rim `1 2 3 4 6` -/

def uE (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 3) - (x 4 - x 5)
def cE : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
theorem cinjE : Function.Injective cE := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp [cE] at h)
theorem cycE : S0xCycUD s0x_S24 cE {0, 1, 2, 3, 4, 6} {5, 7, 8} := by decide +kernel

theorem isRupert_seamGe_E1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, uE x⟫) (h1 : 0 < ⟪F.N 1, uE x⟫) (h2 : 0 < ⟪F.N 2, uE x⟫)
    (h4 : 0 < ⟪F.N 4, uE x⟫) (h5 : ⟪F.N 5, uE x⟫ < 0) (h6 : 0 < ⟪F.N 6, uE x⟫)
    (h7 : ⟪F.N 7, uE x⟫ < 0) (h8 : ⟪F.N 8, uE x⟫ < 0)
    (f16 : 0 < ⟪x 1 - x 6, uE x⟫) (f23 : 0 < ⟪x 2 - x 3, uE x⟫) (f64 : 0 < ⟪x 6 - x 4, uE x⟫) :
    IsRupert (Finset.univ.image x) := by
  refine fcc24 F (by norm_num) cinjE cycE (f := 3) (Or.inl ⟨by decide, by decide⟩)
    (p := 0) (v := 1) (by decide) (by decide) ?_ (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, absurd rfl htf, h4, h6]) (by
      intro t ht htf; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h5, h7, h8]) ?_
  · simp only [uE, inner_add_right, inner_sub_right]
    linarith [inner_eq_of_mem F (f := 3) (a := 0) (b := 3) (by decide) (by decide),
      inner_eq_of_mem F (f := 3) (a := 4) (b := 5) (by decide) (by decide)]
  · simp only [inner_sub_left] at f16 f23 f64
    exact robE1 _ (by simp [cE]; linarith) (by simp [cE]; linarith) (by simp [cE]; linarith)

/-! ### Satisfiability -/

noncomputable def xsA : Fin 7 → ℝ³ :=
  ![!₂[2, 0, 0], !₂[0, 0, 0], !₂[0, 3, 0], !₂[3/2, 117/32, 7/8], !₂[1, 3/8, 1], !₂[9/4, 27/8, 1/8], !₂[0, 0, 1]]

noncomputable def NsA : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[3, 2, -60], !₂[71, -8, 74], !₂[3, -8, 6], !₂[-1, 0, 0], !₂[-21, 152, -78], !₂[-35, 16, 48], !₂[-3, 8, 198]]

noncomputable def csA : Fin 9 → ℝ := ![0, 0, 6, 142, 6, 0, 456, 48, 198]

noncomputable def FsA : S0xFac 9 s0x_S24 xsA where
  f t y := ⟪NsA t, y⟫ - csA t
  N := NsA
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsA, xsA, csA] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsA, xsA, csA] <;> norm_num)

/-- Satisfiability: all hypotheses of `isRupert_seamGe_E0A` hold at this explicit shape (identity metric). -/
theorem sat_E0A : IsRupert (Finset.univ.image xsA) := by
  apply isRupert_seamGe_E0A FsA <;>
    simp only [FsA, NsA, xsA, csA, uA, SeamInst.inner3, PiLp.sub_apply, PiLp.add_apply] <;> norm_num

noncomputable def xsB : Fin 7 → ℝ³ :=
  ![!₂[1, -1/2, -1], !₂[0, 0, 0], !₂[0, 1, 0], !₂[9/8, 5/8, -1/8], !₂[3/4, -1/4, 3/4], !₂[5/4, 1/2, -1], !₂[0, 0, 1]]

noncomputable def NsB : Fin 9 → ℝ³ :=
  ![!₂[-1, 0, -1], !₂[-1, -2, 0], !₂[-8, 2, -11], !₂[56, -14, 10], !₂[-3, -10, 1], !₂[-1, 0, 0], !₂[10, 31, -3], !₂[4, 9, 9], !₂[7, 9, 12]]

noncomputable def csB : Fin 9 → ℝ := ![0, 0, 2, 53, 1, 0, 31, 9, 12]

noncomputable def FsB : S0xFac 9 s0x_S24 xsB where
  f t y := ⟪NsB t, y⟫ - csB t
  N := NsB
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsB, xsB, csB] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsB, xsB, csB] <;> norm_num)

/-- Satisfiability: all hypotheses of `isRupert_seamGe_E0B` hold at this explicit shape (identity metric). -/
theorem sat_E0B : IsRupert (Finset.univ.image xsB) := by
  apply isRupert_seamGe_E0B FsB <;>
    simp only [FsB, NsB, xsB, csB, uB, SeamInst.inner3, PiLp.sub_apply, PiLp.add_apply] <;> norm_num

noncomputable def xsC : Fin 7 → ℝ³ :=
  ![!₂[2, -1, -1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[3, 5/4, 21/16], !₂[3/2, -1/4, 3], !₂[3, 1/2, -3/4], !₂[0, 0, 3]]

noncomputable def NsC : Fin 9 → ℝ³ :=
  ![!₂[-1, 0, -2], !₂[-1, -2, 0], !₂[-1, 2, -8], !₂[31, -22, 8], !₂[-1, -6, 1], !₂[-1, 0, 0], !₂[9, 22, -8], !₂[-1, 24, 16], !₂[9, 54, 56]]

noncomputable def csC : Fin 9 → ℝ := ![0, 0, 4, 76, 3, 0, 44, 48, 168]

noncomputable def FsC : S0xFac 9 s0x_S24 xsC where
  f t y := ⟪NsC t, y⟫ - csC t
  N := NsC
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsC, xsC, csC] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsC, xsC, csC] <;> norm_num)

/-- Satisfiability: all hypotheses of `isRupert_seamGe_E0C` hold at this explicit shape (identity metric). -/
theorem sat_E0C : IsRupert (Finset.univ.image xsC) := by
  apply isRupert_seamGe_E0C FsC <;>
    simp only [FsC, NsC, xsC, csC, uC, SeamInst.inner3, PiLp.sub_apply, PiLp.add_apply] <;> norm_num

noncomputable def xsE1 : Fin 7 → ℝ³ :=
  ![!₂[3, 1/2, 0], !₂[0, 0, 0], !₂[0, 3, 0], !₂[3, 5, 15/8], !₂[9/4, 9/8, 2], !₂[27/8, 51/16, 1/4], !₂[0, 0, 2]]

noncomputable def NsE1 : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[1, -6, 0], !₂[5, 6, -72], !₂[167, -30, 72], !₂[1, -2, 1], !₂[-1, 0, 0], !₂[19, 714, -792], !₂[-77, 48, 72], !₂[-1, 2, 56]]

noncomputable def csE1 : Fin 9 → ℝ := ![0, 0, 18, 486, 2, 0, 2142, 144, 112]

noncomputable def FsE1 : S0xFac 9 s0x_S24 xsE1 where
  f t y := ⟪NsE1 t, y⟫ - csE1 t
  N := NsE1
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsE1, xsE1, csE1] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, NsE1, xsE1, csE1] <;> norm_num)

/-- Satisfiability: all hypotheses of `isRupert_seamGe_E1` hold at this explicit shape (identity metric). -/
theorem sat_E1 : IsRupert (Finset.univ.image xsE1) := by
  apply isRupert_seamGe_E1 FsE1 <;>
    simp only [FsE1, NsE1, xsE1, csE1, uE, SeamInst.inner3, PiLp.sub_apply, PiLp.add_apply] <;> norm_num

end Minimality.SeamGeFCC

