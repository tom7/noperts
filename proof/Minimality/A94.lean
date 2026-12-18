module

public import Minimality.A92
public import Minimality.A76
public import Minimality.G13Assembly2
public import Minimality.G10DUWire

@[expose] public section

set_option autoImplicit false

/-!
# A94: the rim-0125 normal certificate (Astra A90 sec. 1b), general facet statement

Facets of `s0x_S24`: `0:012, 1:016, 2:025, 3:0345, 4:046, 5:126, 6:235, 7:236, 8:346`.  Astra's `n0,n1,n2,n3,n5,n6` are
`F.N 0,1,2,3,5,6`; her `R = G^-1 (1,1,-m)^T` is the physical normal `F.N 2` of facet 025, and `n_l(R)` is `<F.N l, F.N 2>`
(`R_A > 0, R_B > 0, R_C < 0` are `n5(R) < 0, n1(R) < 0, n0(R) > 0`).
Lex view `(N2, E - kappa (x5 - x0), 0)`, `E = x5 - x2`, rim `0,1,2,5`, up `{0,2}`, down `{1,3,5,6}`.
-/

namespace Minimality.A94

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

def rimR0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

theorem rimR0125_inj : Function.Injective rimR0125 := by decide
theorem rimR0125_cyc : S0xCycUD s0x_S24 rimR0125 {0, 2} {1, 3, 5, 6} := by decide +kernel
/-- edge pairs: `z1 < z0` (positions `(1,0)`), `z2 < z5` (positions `(2,3)`). -/
def prs0125 : List (ℕ × ℕ) := [(1, 0), (2, 3)]
theorem prs0125_ok : pairsRU 4 prs0125 = true := by decide +kernel

/-- the tilt constant `kappa = |E|^2 / (2 (|E.N| + 1))` -/
noncomputable def kapT (E N : ℝ³) : ℝ := ⟪E, E⟫ / (2 * (|⟪E, N⟫| + 1))

theorem kap_pos {E N : ℝ³} (h : 0 < ⟪E, E⟫) : 0 < kapT E N := by
  unfold kapT; positivity

/-- `E . (E - kappa N) > 0` -/
theorem tilt_pos {E N : ℝ³} (h : 0 < ⟪E, E⟫) : 0 < ⟪E, E - kapT E N • N⟫ := by
  have hk := kap_pos (N := N) h
  have h1 : kapT E N * |⟪E, N⟫| ≤ ⟪E, E⟫ / 2 := by
    unfold kapT
    have : 0 < 2 * (|⟪E, N⟫| + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ this (by norm_num)]
    nlinarith [abs_nonneg ⟪E, N⟫]
  rw [inner_sub_right, real_inner_smul_right]
  have := neg_abs_le ⟪E, N⟫
  have h2 := le_abs_self ⟪E, N⟫
  nlinarith

theorem N2_inner_x (F : S0xFac 9 s0x_S24 x) (a b : Fin 7) :
    ⟪F.N 2, x a - x b⟫ = F.f 2 (x a) - F.f 2 (x b) := F.inner_sub 2 a b

theorem rimR0125_closer (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, F.N 2⟫) (h1 : ⟪F.N 1, F.N 2⟫ < 0) (h3 : ⟪F.N 3, F.N 2⟫ < 0)
    (h5 : ⟪F.N 5, F.N 2⟫ < 0) (h6 : ⟪F.N 6, F.N 2⟫ ≤ 0) : Gen.LexAny F := by
  set E : ℝ³ := x 5 - x 2 with hE
  set Nn : ℝ³ := x 5 - x 0 with hNn
  -- facet values
  have f2_0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have f2_2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have f2_5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have f2_1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f6_5 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have f6_2 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have f6_0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hEE : 0 < ⟪E, E⟫ := by
    have hne : E ≠ 0 := by
      intro h
      have := F.inner_sub 3 5 2
      rw [← hE, h, inner_zero_right] at this
      linarith
    exact real_inner_self_pos.2 hne
  have n2E : ⟪F.N 2, E⟫ = 0 := by rw [hE, F.inner_sub]; linarith
  have n6E : ⟪F.N 6, E⟫ = 0 := by rw [hE, F.inner_sub]; linarith
  have n6N : ⟪F.N 6, Nn⟫ > 0 := by rw [hNn, F.inner_sub]; linarith
  have n2N : ⟪F.N 2, Nn⟫ = 0 := by rw [hNn, F.inner_sub]; linarith
  have hk := kap_pos (N := Nn) hEE
  have hd : ⟪F.N 6, E - kapT E Nn • Nn⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right, n6E]; nlinarith
  have h22 : 0 < ⟪F.N 2, F.N 2⟫ := by
    have : ⟪F.N 2, x 0 - x 1⟫ = -F.f 2 (x 1) := by rw [F.inner_sub]; linarith
    have hne : F.N 2 ≠ 0 := by
      intro h; rw [h, inner_zero_left] at this; linarith
    exact real_inner_self_pos.2 hne
  refine gen_closer F rimR0125 (by norm_num) rimR0125_inj {0, 2} {1, 3, 5, 6} rimR0125_cyc (F.N 2)
    (E - kapT E Nn • Nn) 0 ?_ ?_ prs0125 ?_ prs0125_ok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos h0
    · exact lp_pos h22
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg h1
    · exact lp_neg h3
    · exact lp_neg h5
    · rcases h6.lt_or_eq with h | h
      · exact lp_neg h
      · exact lp_tie (by linarith) (by linarith)
  · have hz10 : ⟪x 1, F.N 2⟫ < ⟪x 0, F.N 2⟫ := by
      have h := F.inner_sub 2 1 0
      rw [inner_sub_right, real_inner_comm (x 1) (F.N 2), real_inner_comm (x 0) (F.N 2)] at h
      linarith
    have hz25 : ⟪x 2, F.N 2⟫ = ⟪x 5, F.N 2⟫ := by
      have h := F.inner_sub 2 2 5
      rw [inner_sub_right, real_inner_comm (x 2) (F.N 2), real_inner_comm (x 5) (F.N 2)] at h
      linarith
    have hz25' : ⟪x 2, E - kapT E Nn • Nn⟫ < ⟪x 5, E - kapT E Nn • Nn⟫ := by
      have h := tilt_pos (N := Nn) hEE
      have e : ⟪x 5, E - kapT E Nn • Nn⟫ - ⟪x 2, E - kapT E Nn • Nn⟫ = ⟪E, E - kapT E Nn • Nn⟫ := by
        rw [hE, ← inner_sub_left]
      linarith
    intro p hp
    simp only [prs0125, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have e1 : rimR0125 (((1 : ℕ) : ℕ) : ZMod 4) = 1 := by decide
      have e0 : rimR0125 (((0 : ℕ) : ℕ) : ZMod 4) = 0 := by decide
      simp only [e1, e0]
      exact ll_of_lt hz10
    · have e1 : rimR0125 (((2 : ℕ) : ℕ) : ZMod 4) = 2 := by decide
      have e0 : rimR0125 (((3 : ℕ) : ℕ) : ZMod 4) = 5 := by decide
      simp only [e1, e0]
      exact ll_of_eq_lt hz25 hz25'

/-- the `n6(R) = 0` boundary is the `lp_tie` branch above (strict `n6(E - kappa N) < 0`). -/
theorem rimR0125_closer_tie (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, F.N 2⟫) (h1 : ⟪F.N 1, F.N 2⟫ < 0) (h3 : ⟪F.N 3, F.N 2⟫ < 0)
    (h5 : ⟪F.N 5, F.N 2⟫ < 0) (h6 : ⟪F.N 6, F.N 2⟫ = 0) : Gen.LexAny F :=
  rimR0125_closer F h0 h1 h3 h5 h6.le

def r2501 : ZMod 4 → Fin 7 := ![2, 5, 0, 1]
theorem r2501_inj : Function.Injective r2501 := by decide

theorem orth3_zero {u p q r : ℝ³} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : ⟪p, q⟫ = 0) (hpr : ⟪p, r⟫ = 0) (hqr : ⟪q, r⟫ = 0)
    (up : ⟪u, p⟫ = 0) (uq : ⟪u, q⟫ = 0) (ur : ⟪u, r⟫ = 0) : u = 0 := by
  let v : Fin 3 → ℝ³ := ![p, q, r]
  have hv0 : ∀ i, v i ≠ 0 := by intro i; fin_cases i <;> simpa [v]
  have hort : Pairwise (fun i j => ⟪v i, v j⟫ = 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa [v, real_inner_comm] using ‹_›
  have hli : LinearIndependent ℝ v := linearIndependent_of_ne_zero_of_inner_eq_zero hv0 hort
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hu : ∀ i, ⟪u, v i⟫ = 0 := by intro i; fin_cases i <;> simpa [v]
  have hmem : u ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; trivial
  have : ⟪u, u⟫ = 0 := by
    refine Submodule.span_induction (p := fun w _ => ⟪u, w⟫ = 0) ?_ ?_ ?_ ?_ hmem
    · rintro w ⟨i, rfl⟩; exact hu i
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c w _ hw; rw [real_inner_smul_right, hw, mul_zero]
  exact inner_self_eq_zero.1 this


theorem foot_sign {E R Nn T W : ℝ³} (hE : E ≠ 0) (hRE : ⟪R, E⟫ = 0) (hRN : ⟪R, Nn⟫ = 0)
    (hTE : ⟪T, E⟫ = 0) (hWE : ⟪W, E⟫ = 0) (hWN : 0 < ⟪W, Nn⟫) (hWT : ⟪W, T⟫ = 0)
    (hRT : 0 < ⟪R, T⟫) (hWR : 0 < ⟪W, R⟫) : ⟪Nn, T⟫ < 0 := by
  have hEE : 0 < ⟪E, E⟫ := real_inner_self_pos.2 hE
  set c : ℝ := ⟪Nn, E⟫ / ⟪E, E⟫ with hc
  set Np : ℝ³ := Nn - c • E with hNp
  have hNpE : ⟪Np, E⟫ = 0 := by
    rw [hNp, inner_sub_left, real_inner_smul_left, hc]; field_simp; ring
  have hWNp : ⟪W, Np⟫ = ⟪W, Nn⟫ := by
    rw [hNp, inner_sub_right, real_inner_smul_right, hWE]; ring
  have hNp0 : Np ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hWNp; linarith
  have hR0 : R ≠ 0 := by
    intro h; rw [h, inner_zero_left] at hRT; linarith
  have hRNp : ⟪R, Np⟫ = 0 := by
    rw [hNp, inner_sub_right, real_inner_smul_right, hRN, hRE]; ring
  have hRR : 0 < ⟪R, R⟫ := real_inner_self_pos.2 hR0
  have hNN : 0 < ⟪Np, Np⟫ := real_inner_self_pos.2 hNp0
  set a : ℝ := ⟪T, R⟫ / ⟪R, R⟫ with ha
  set b : ℝ := ⟪T, Np⟫ / ⟪Np, Np⟫ with hb
  have hu : T - a • R - b • Np = 0 := by
    refine orth3_zero hR0 hNp0 hE hRNp hRE hNpE ?_ ?_ ?_
    · simp only [inner_sub_left, real_inner_smul_left, real_inner_comm R Np, hRNp, hRR.ne', ha,
        real_inner_comm R T]
      field_simp; ring
    · simp only [inner_sub_left, real_inner_smul_left, hRNp, real_inner_comm Np R, hb]
      field_simp; simp [hRNp, real_inner_comm Np R]
    · simp only [inner_sub_left, real_inner_smul_left, hTE, hRE, hNpE]; ring
  have hT : T = a • R + b • Np := by
    have h := hu; rw [sub_sub, sub_eq_zero] at h; exact h
  have apos : 0 < a := by
    have : 0 < ⟪T, R⟫ := by rw [real_inner_comm]; exact hRT
    exact div_pos this hRR
  have h1 : a * ⟪W, R⟫ + b * ⟪W, Nn⟫ = 0 := by
    have := hWT; rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right, hWNp] at this
    exact this
  have bneg : b < 0 := by nlinarith [mul_pos apos hWR]
  have h2 : ⟪Nn, T⟫ = b * ⟪Np, Np⟫ := by
    have hNn : Nn = Np + c • E := by rw [hNp]; abel
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪Nn, R⟫ = 0 := by rw [real_inner_comm]; exact hRN
    have e2 : ⟪Nn, Np⟫ = ⟪Np, Np⟫ := by
      conv_lhs => rw [hNn]
      rw [inner_add_left, real_inner_smul_left, real_inner_comm Np E, hNpE]; ring
    rw [e1, e2]; ring
  rw [h2]; exact mul_neg_of_neg_of_pos bneg hNN


open Minimality.T24.Kenobi Minimality.LCCell in
/-- sec. 1c: the `235 / 25 / 3` chord letter removes the last facing.  `T` is the foot vector of apex 3 on chord `25`;
given its facet rows (`n0,n2 > 0`, `n1,n3,n5 < 0`) and `z1(T) < z2(T)`, `¬ LCTriAny F` forces `n6(R) <= 0`
(`R = N2`).  (Astra's (3)-(5) are sufficient coordinate conditions for the rows.) -/
theorem lc235_excl (F : S0xFac 9 s0x_S24 x) (hLC : ¬ LCTriAny F)
    (hT0 : 0 < ⟪F.N 0, footVec (x 2) (x 5) (x 3)⟫) (hT2 : 0 < ⟪F.N 2, footVec (x 2) (x 5) (x 3)⟫)
    (hT1 : ⟪F.N 1, footVec (x 2) (x 5) (x 3)⟫ < 0) (hT3 : ⟪F.N 3, footVec (x 2) (x 5) (x 3)⟫ < 0)
    (hT5 : ⟪F.N 5, footVec (x 2) (x 5) (x 3)⟫ < 0)
    (hz1 : ⟪x 1, footVec (x 2) (x 5) (x 3)⟫ < ⟪x 2, footVec (x 2) (x 5) (x 3)⟫) :
    ⟪F.N 6, F.N 2⟫ ≤ 0 := by
  by_contra hpos; push Not at hpos
  apply hLC
  set T := footVec (x 2) (x 5) (x 3) with hT
  have f6_5 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have f6_2 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have f6_0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hne : x 2 ≠ x 5 := by
    intro h
    have := F.inner_sub 3 5 2
    rw [h, sub_self, inner_zero_right] at this
    rw [h] at f3_2; linarith
  have tie : ⟪x 2, T⟫ = ⟪x 5, T⟫ := footVec_tie hne
  have hE : x 5 - x 2 ≠ 0 := sub_ne_zero.2 hne.symm
  have hTE : ⟪T, x 5 - x 2⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, tie]; ring
  have hWN : 0 < ⟪F.N 6, x 5 - x 0⟫ := by rw [F.inner_sub]; linarith
  have hWT : ⟪F.N 6, T⟫ = 0 :=
    footVec_perp (kfacet_perp F (f := 6) (p := 2) (q := 3) (by decide) (by decide))
      (kfacet_perp F (f := 6) (p := 5) (q := 3) (by decide) (by decide))
  have fs := foot_sign hE (kfacet_perp F (f := 2) (p := 5) (q := 2) (by decide) (by decide))
    (kfacet_perp F (f := 2) (p := 5) (q := 0) (by decide) (by decide)) hTE
    (kfacet_perp F (f := 6) (p := 5) (q := 2) (by decide) (by decide)) hWN hWT hT2 hpos
  have hz05 : ⟪x 5, T⟫ < ⟪x 0, T⟫ := by rw [inner_sub_left] at fs; linarith
  let r : ZMod 4 → Fin 7 := r2501
  have hr : Function.Injective r := r2501_inj
  have hpath : S0xPathUD s0x_S24 r {0, 2} {1, 3, 5} := by unfold S0xPathUD; decide
  have hcell : CellAt F {0, 2} {1, 3, 5} T := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hT0
      · exact hT2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hT1
      · exact hT3
      · exact hT5
  have key : ∀ q : Fin 7, q ∈ s0x_S24 6 → q ≠ 2 → q ≠ 5 → q ≠ 3 → False := by decide
  have hdist : Function.Injective (skipAt (m := 3) (fun i => ⟪x (r i), T⟫) 0) := by
    have hv : ∀ j : ZMod 3, skipAt (m := 3) (fun i => ⟪x (r i), T⟫) 0 j =
        (![⟪x 5, T⟫, ⟪x 0, T⟫, ⟪x 1, T⟫] : Fin 3 → ℝ) j := by
      intro j; fin_cases j <;> rfl
    intro i j hij
    rw [hv, hv] at hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp at hij; linarith)
  exact ⟨6, 2, 5, 3, by decide, by decide, by decide,
    lcRows_of_cell_four F (f := 6) (a := 2) (b := 5) (c := 3) (by decide) (by decide) (by decide)
      r hr rfl rfl (by decide) hpath hcell
      (fun q hq h1 h2 h3 => (key q hq h1 h2 h3).elim) hdist⟩


/-- the five facet signs of `rimR0125_closer` at the facet-025 normal `F.N 2` -/
def Sig0125 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, F.N 2⟫ ∧ ⟪F.N 1, F.N 2⟫ < 0 ∧ ⟪F.N 3, F.N 2⟫ < 0 ∧ ⟪F.N 5, F.N 2⟫ < 0 ∧ ⟪F.N 6, F.N 2⟫ ≤ 0

open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.A65 Minimality.A66 Minimality.A70
/-- **Leaf b** after A94: `A76.LeafBRestP1T` with the rim-0125 normal certificate failing in both pi24 frames. -/
def LeafBRestP1T2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), T24.Corner.CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → Res236K.P4 x ≤ 0 → Res236K.P5 x ≤ 0 →
    0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) → oblX0 x 3 < 1 → A65.tau x ≤ 0 →
    ¬ Sig0125 F → ¬ Sig0125 (Sym.sym24 F) → False

theorem leafBRestP1T_of (h : LeafBRestP1T2) : A76.LeafBRestP1T := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp hτ
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  refine h x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp hτ ?_ ?_
  · rintro ⟨a, b, c, d, e⟩; exact hCR.2.1.1.2.2.2.1 (rimR0125_closer F a b c d e)
  · rintro ⟨a, b, c, d, e⟩; exact hCR'.2.1.1.2.2.2.1 (rimR0125_closer (Sym.sym24 F) a b c d e)

end Minimality.A94
