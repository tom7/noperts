module

public import Minimality.A58
public import Minimality.A54
public import Minimality.A585
public import Minimality.A11
public import Minimality.A48b
public import Minimality.A20OrbitMirror
public import Minimality.EdgeOrbitMirror
public import Minimality.A601

@[expose] public section

set_option autoImplicit false

/-!
# A59: Astra A59 sec. 1 / A60 sec. 1 -- the second split orbit at the K1 rim `0-1-2-3-4`

Lex view `(u, D, A)` (`u = x3 - x6`, `D = x2 - x6`, `A = x0 - x1`), i.e. `T = u + ε D` tilted by `A`; up facets
`{0,2,3,6}`, down `{1,4,5,7,8}`, rim `0-1-2-3-4` (`WallEdges.cT4`, `A54.patT4`).

* `j8a` (A59 1a, `z3 > z2`): base `34`, corner `2`; rows from the Binet-Cauchy identity with the two facets `3, 8`
  through edge `34`: the row signs are the signs of `n8(e)`.  Needs `J8 < 0` (`⟪N8, B⟫ < 0`), `P4 <= 0`,
  `z0 < z2` at `u`.  NO depth guard on `x3 - x0`.
* `j8b` (A59 1b, `z3 <= z2`): base `12`, corner `3`; rows in the frame `A, B, C` (`det3 e B w = (α γ' - γ α') σ0`).
  Needs `K8 > 0`, `c p > (1 - a)(1 - r)` and the depth guards `z0 < z3`, `z1 < z3` at `u`.
  The guard `z1 < z3` is NOT in A59/A60 (their (2) lists only `z2 > z1, z2 > z0, z0 >= z4, z3 > z0`, but the row of
  edge `01` at its end `1` needs it); it is the named gap `Guard1b`.
* `j8_split` / `j8_split_mirror`: the bare Res236W context.
* `leafB_of`: leaf b from `Guard1b` and the remainder `LeafBRest` (`0 <= J8`, `0 <= J8'`).
-/

namespace Minimality.A59

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635

variable {x : Fin 7 → ℝ³}

/-! ## Pure helpers -/

/-- `0 < a + P b` for every `P > 0` gives `LexPos3 a b c`. -/
theorem lex_of_all {a b : ℝ} (c : ℝ) (h : ∀ P : ℝ, 0 < P → 0 < a + P * b) : LexPos3 a b c := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exfalso
    have hb1 : 0 < |b| + 1 := by positivity
    set P : ℝ := -a / (2 * (|b| + 1)) with hP
    have hPpos : 0 < P := div_pos (by linarith) (by positivity)
    have h1 : P * b ≤ P * (|b| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) hPpos.le
    have h2 : P * (|b| + 1) = -a / 2 := by
      rw [hP, div_mul_eq_mul_div, mul_div_mul_right _ _ hb1.ne']
    have := h P hPpos
    linarith
  · exact Or.inr ⟨ha, Or.inl (by have := h 1 one_pos; rw [ha] at this; linarith)⟩
  · exact Or.inl ha

/-- `det3 e B w` in a frame `A, B, C` with `e, w` given by coordinates. -/
theorem det_cap (A B C : ℝ³) (α β γ α' β' γ' : ℝ) :
    Minimality.det3 (α • A + β • B + γ • C) B (α' • A + β' • B + γ' • C) =
      (α * γ' - γ * α') * Minimality.det3 A B C := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dB (A B C : ℝ³) {e w : ℝ³} {α β γ α' β' γ' : ℝ} (he : e = α • A + β • B + γ • C)
    (hw : w = α' • A + β' • B + γ' • C) :
    Minimality.det3 e B w = (α * γ' - γ * α') * Minimality.det3 A B C := by
  rw [he, hw]; exact det_cap A B C α β γ α' β' γ'

/-- A split row with a strict leading determinant. -/
theorem row_of {dep e N b d1 d2 : ℝ³} (σ s : ℝ)
    (hdep : LexPos3 (s * ⟪dep, b⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫))
    (hdet : LexPos3 (σ * s * Minimality.det3 e N b) (σ * s * Minimality.det3 e N d1)
      (σ * s * Minimality.det3 e N d2)) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, b⟫) (s' * ⟪dep, d1⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (σ * s' * Minimality.det3 e N b) (σ * s' * Minimality.det3 e N d1)
        (σ * s' * Minimality.det3 e N d2) := ⟨s, hdep, hdet⟩

theorem rowsF3 : ∀ i j : Fin 5, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
theorem rowsZ3 : ∀ i j : ZMod 5, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rowsF3

/-! ## Facet signs at the lex view `(u, D, A)` -/

theorem fac_lex (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 ≤ 1) (hω3 : 0 < omega3 x)
    (hω5 : 0 < omega5 x) :
    ∀ t : Fin 9, LexPos3 (if A54.patT4 t then ⟪F.N t, x 3 - x 6⟫ else -⟪F.N t, x 3 - x 6⟫)
      (if A54.patT4 t then ⟪F.N t, x 2 - x 6⟫ else -⟪F.N t, x 2 - x 6⟫)
      (if A54.patT4 t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
  have K := fun (P : ℝ) (hP : 0 < P) => k1_signs F hr hω5 1 P zero_le_one hP
  have ex : ∀ (n : ℝ³) (P : ℝ), ⟪n, (1 : ℝ) • (x 3 - x 6) + P • (x 2 - x 6)⟫ =
      ⟪n, x 3 - x 6⟫ + P * ⟪n, x 2 - x 6⟫ := by
    intro n P; simp only [inner_add_right, real_inner_smul_right, one_mul]
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have L0 : LexPos3 ⟪F.N 0, x 3 - x 6⟫ ⟪F.N 0, x 2 - x 6⟫ ⟪F.N 0, x 0 - x 1⟫ :=
    lex_of_all _ fun P hP => by rw [← ex]; exact (K P hP).1
  have L2 : LexPos3 ⟪F.N 2, x 3 - x 6⟫ ⟪F.N 2, x 2 - x 6⟫ ⟪F.N 2, x 0 - x 1⟫ :=
    lex_of_all _ fun P hP => by rw [← ex]; exact (K P hP).2.1
  have L6 : LexPos3 ⟪F.N 6, x 3 - x 6⟫ ⟪F.N 6, x 2 - x 6⟫ ⟪F.N 6, x 0 - x 1⟫ :=
    lex_of_all _ fun P hP => by rw [← ex]; exact (K P hP).2.2.1
  have L1 : LexPos3 (-⟪F.N 1, x 3 - x 6⟫) (-⟪F.N 1, x 2 - x 6⟫) (-⟪F.N 1, x 0 - x 1⟫) :=
    lex_of_all _ fun P hP => by have := (K P hP).2.2.2.1; rw [ex] at this; linarith
  have L4 : LexPos3 (-⟪F.N 4, x 3 - x 6⟫) (-⟪F.N 4, x 2 - x 6⟫) (-⟪F.N 4, x 0 - x 1⟫) :=
    lex_of_all _ fun P hP => by have := (K P hP).2.2.2.2.1; rw [ex] at this; linarith
  have L8 : LexPos3 (-⟪F.N 8, x 3 - x 6⟫) (-⟪F.N 8, x 2 - x 6⟫) (-⟪F.N 8, x 0 - x 1⟫) :=
    lex_of_all _ fun P hP => by have := (K P hP).2.2.2.2.2.1; rw [ex] at this; linarith
  have L3 : LexPos3 ⟪F.N 3, x 3 - x 6⟫ ⟪F.N 3, x 2 - x 6⟫ ⟪F.N 3, x 0 - x 1⟫ :=
    Or.inl (by rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)])
  have L5 : LexPos3 (-⟪F.N 5, x 3 - x 6⟫) (-⟪F.N 5, x 2 - x 6⟫) (-⟪F.N 5, x 0 - x 1⟫) := by
    have h := B17.b17_frep F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
    have f5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    refine Or.inl (neg_pos.2 ?_)
    rw [F.inner_sub, F.zero 5 6 (by decide)]
    nlinarith [mul_pos hp (neg_pos.2 f5)]
  have L7 : LexPos3 (-⟪F.N 7, x 3 - x 6⟫) (-⟪F.N 7, x 2 - x 6⟫) (-⟪F.N 7, x 0 - x 1⟫) :=
    B17.lp_tie2 (by rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring)
      (by rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring)
      (neg_pos.2 (n7_A F hω3))
  intro t; fin_cases t
  · simpa [A54.patT4] using L0
  · simpa [A54.patT4] using L1
  · simpa [A54.patT4] using L2
  · simpa [A54.patT4] using L3
  · simpa [A54.patT4] using L4
  · simpa [A54.patT4] using L5
  · simpa [A54.patT4] using L6
  · simpa [A54.patT4] using L7
  · simpa [A54.patT4] using L8

/-! ## A59 1a: `z3 > z2`, base `34`, corner `2` -/

/-- Binet-Cauchy for the edge `34` (facets `3, 8`). -/
theorem det_a (F : S0xFac 9 s0x_S24 x) (e w : ℝ³) (hw : ⟪F.N 8, w⟫ = 0) :
    -Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3) * Minimality.det3 e (x 4 - x 3) w =
      ⟪x 4 - x 3, x 4 - x 3⟫ * ⟪F.N 8, e⟫ * ⟪F.N 3, w⟫ := by
  have h := Gen.det3_mul_det3_ortho (F.N 8) (F.N 3) (x 4 - x 3) e (x 4 - x 3) w
  have a8 : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 3 (by decide)]; ring
  have a3 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide)]; ring
  rw [a8, a3, hw] at h
  linear_combination -h

/-- **A59 1a.** -/
theorem j8a (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫))
    (hJ : ⟪F.N 8, x 2 - x 1⟫ < 0) (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (hP4 : P4 x ≤ 0)
    (huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫) : Gen.SplitAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have Tt := M4.type24OfFac F
  have hq : 0 < oblX2 x 3 := Tt.X2_pos (v := 3) (by decide)
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have f81 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have f82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have f80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hJ' : F.f 8 (x 2) - F.f 8 (x 1) < 0 := by rw [← F.inner_sub]; exact hJ
  have hI : F.f 8 (x 1) < F.f 8 (x 0) := by
    have h := B17.b17_frep F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at h
    have key : 0 < oblX0 x 3 * (F.f 8 (x 0) - F.f 8 (x 1)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 f81.le), mul_pos hq (neg_pos.2 hJ')]
    exact sub_pos.1 (pos_of_mul_pos_right key hp.le)
  have hNN : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have n3u : 0 < ⟪F.N 3, x 3 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have n8u : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
  have rowA : ∀ (e : ℝ³) (s : ℝ), 0 < s * ⟪F.N 8, e⟫ →
      LexPos3 (-Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3) * s * Minimality.det3 e (x 4 - x 3) (x 3 - x 6))
        (-Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3) * s * Minimality.det3 e (x 4 - x 3) (x 2 - x 6))
        (-Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3) * s * Minimality.det3 e (x 4 - x 3) (x 0 - x 1)) := by
    intro e s hs
    have e1 := det_a F e (x 3 - x 6) n8u
    have : -Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3) * s * Minimality.det3 e (x 4 - x 3) (x 3 - x 6) =
        (s * ⟪F.N 8, e⟫) * (⟪x 4 - x 3, x 4 - x 3⟫ * ⟪F.N 3, x 3 - x 6⟫) := by linear_combination s * e1
    exact Or.inl (by rw [this]; exact mul_pos hs (mul_pos hNN n3u))
  have dB := fun (P : ℝ) (hP : 0 < P) => k1_depthB F hO hr hrow 1 P zero_le_one hP
  have L21 : LexPos3 (-1 * ⟪x 1 - x 2, x 3 - x 6⟫) (-1 * ⟪x 1 - x 2, x 2 - x 6⟫)
      (-1 * ⟪x 1 - x 2, x 0 - x 1⟫) := by
    have e : ∀ w : ℝ³, -1 * ⟪x 1 - x 2, w⟫ = ⟪x 2 - x 1, w⟫ := fun w => by
      simp only [inner_sub_left]; ring
    rw [e, e, e]
    exact lex_of_all _ fun P hP => by
      have := dB P hP; simp only [inner_add_right, real_inner_smul_right, one_mul] at this; exact this
  have hP4' := hP4
  unfold P4 at hP4'
  rw [inner_sub_left] at hP4'
  refine Gen.splitAny_of_lex3 F (by norm_num) WallEdges.cT4 WallEdges.cT4_inj A54.patT4 A54.cT4_ok
    (x 3 - x 6) (x 2 - x 6) (x 0 - x 1) (fac_lex F hr hω3 hω5) 3 2 (by decide) (by decide)
    (-Minimality.det3 (F.N 8) (F.N 3) (x 4 - x 3)) ?_
  intro i hi j hj hjc
  rcases rowsZ3 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine row_of (dep := x 0 - x 2) (e := x 1 - x 0) (N := x 4 - x 3) _ (-1)
      (Or.inl (by rw [inner_sub_left]; linarith)) (rowA _ _ ?_)
    rw [F.inner_sub]; linarith
  · refine row_of (dep := x 1 - x 2) (e := x 1 - x 0) (N := x 4 - x 3) _ (-1) L21 (rowA _ _ ?_)
    rw [F.inner_sub]; linarith
  · refine row_of (dep := x 1 - x 2) (e := x 2 - x 1) (N := x 4 - x 3) _ (-1) L21 (rowA _ _ ?_)
    linarith
  · refine row_of (dep := x 3 - x 2) (e := x 3 - x 2) (N := x 4 - x 3) _ 1
      (Or.inl (by linarith)) (rowA _ _ ?_)
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith
  · refine row_of (dep := x 4 - x 2) (e := x 0 - x 4) (N := x 4 - x 3) _ (-1)
      (Or.inl (by rw [inner_sub_left]; linarith)) (rowA _ _ ?_)
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith
  · refine row_of (dep := x 0 - x 2) (e := x 0 - x 4) (N := x 4 - x 3) _ (-1)
      (Or.inl (by rw [inner_sub_left]; linarith)) (rowA _ _ ?_)
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith

/-! ## A59 1b: `z3 <= z2`, base `12`, corner `3` -/

/-- `K8 = p (1 - c) - a (1 - r)` (Astra; `L8 J8 = -K8`). -/
noncomputable def K8 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)

/-- **A59 1b.** -/
theorem j8b (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1) (hK : 0 < K8 x)
    (h40 : (1 - oblX0 x 4) * (1 - oblX6 x 3) < oblX6 x 4 * oblX0 x 3) (hP4 : P4 x ≤ 0)
    (h30 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫) (h31 : ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫)
    (huv : ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0) (hvD : 0 < ⟪x 2 - x 3, x 2 - x 6⟫) : Gen.SplitAny F := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  set A := x 0 - x 1 with hA
  set B := x 2 - x 1 with hB
  set C := x 6 - x 1 with hC
  set σ0 := Minimality.det3 A B C with hσ0
  have hσ : 0 < σ0 * σ0 := mul_self_pos.2 (det3_e026_ne F)
  have r3 := Res236K.hrep' F 3
  have r4 := Res236K.hrep' F 4
  simp only [capView] at r3 r4
  set p := oblX0 x 3
  set q := oblX2 x 3
  set r := oblX6 x 3
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  have vu : x 3 - x 6 = p • A + q • B + (r - 1) • C := by
    rw [show x 3 - x 6 = (x 3 - x 1) - C by rw [hC]; abel, r3]; module
  have vD : x 2 - x 6 = (0 : ℝ) • A + (1 : ℝ) • B + (-1 : ℝ) • C := by rw [hB, hC]; module
  have vA : x 0 - x 1 = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [hA]; module
  have v01 : x 1 - x 0 = (-1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [hA]; module
  have v23 : x 3 - x 2 = p • A + (q - 1) • B + r • C := by
    rw [show x 3 - x 2 = (x 3 - x 1) - B by rw [hB]; abel, r3]; module
  have v34 : x 4 - x 3 = (a - p) • A + (b - q) • B + (c - r) • C := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, r3, r4]; module
  have v40 : x 0 - x 4 = (1 - a) • A + (-b) • B + (-c) • C := by
    rw [show x 0 - x 4 = A - (x 4 - x 1) by rw [hA]; abel, r4]; module
  -- the rows `σ s det3 e B w` with `σ = -σ0`
  have R01 : LexPos3 (-σ0 * -1 * Minimality.det3 (x 1 - x 0) B (x 3 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 1 - x 0) B (x 2 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 1 - x 0) B (x 0 - x 1)) := by
    rw [dB A B C v01 vu, dB A B C v01 vD]
    exact A54.lp_ge (by nlinarith [mul_nonneg hσ.le (sub_nonneg.2 hr)]) (by nlinarith)
  have R23 : LexPos3 (-σ0 * 1 * Minimality.det3 (x 3 - x 2) B (x 3 - x 6))
      (-σ0 * 1 * Minimality.det3 (x 3 - x 2) B (x 2 - x 6))
      (-σ0 * 1 * Minimality.det3 (x 3 - x 2) B (x 0 - x 1)) := by
    rw [dB A B C v23 vu]; exact Or.inl (by nlinarith [mul_pos hσ hp])
  have R34 : LexPos3 (-σ0 * -1 * Minimality.det3 (x 4 - x 3) B (x 3 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 4 - x 3) B (x 2 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 4 - x 3) B (x 0 - x 1)) := by
    rw [dB A B C v34 vu]; unfold K8 at hK; exact Or.inl (by nlinarith [mul_pos hσ hK])
  have R40 : LexPos3 (-σ0 * -1 * Minimality.det3 (x 0 - x 4) B (x 3 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 0 - x 4) B (x 2 - x 6))
      (-σ0 * -1 * Minimality.det3 (x 0 - x 4) B (x 0 - x 1)) := by
    rw [dB A B C v40 vu]; exact Or.inl (by nlinarith [mul_pos hσ (sub_pos.2 h40)])
  have hP4' := hP4
  unfold P4 at hP4'
  rw [inner_sub_left] at hP4'
  rw [inner_sub_left] at huv hvD
  refine Gen.splitAny_of_lex3 F (by norm_num) WallEdges.cT4 WallEdges.cT4_inj A54.patT4 A54.cT4_ok
    (x 3 - x 6) (x 2 - x 6) (x 0 - x 1) (fac_lex F hr hω3 hω5) 1 3 (by decide) (by decide) (-σ0) ?_
  intro i hi j hj hjc
  rcases A54.rowsZ1 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact row_of (dep := x 0 - x 3) _ (-1) (Or.inl (by rw [inner_sub_left]; linarith)) R01
  · exact row_of (dep := x 1 - x 3) _ (-1) (Or.inl (by rw [inner_sub_left]; linarith)) R01
  · exact row_of (dep := x 2 - x 3) _ 1
      (A54.lp_ge (by rw [inner_sub_left]; linarith) (by rw [inner_sub_left]; linarith)) R23
  · exact row_of (dep := x 4 - x 3) _ (-1) (Or.inl (by rw [inner_sub_left]; linarith)) R34
  · exact row_of (dep := x 4 - x 3) _ (-1) (Or.inl (by rw [inner_sub_left]; linarith)) R40
  · exact row_of (dep := x 0 - x 3) _ (-1) (Or.inl (by rw [inner_sub_left]; linarith)) R40

/-! ## Satisfiable instance (A59 sec. 2, scalar shadow of `j8a`'s hypotheses)

Frame `x1 = 0`, `A, B, C` with Gram `diag(.9, 1, 1)`, `x3 = (.806, .97, .97)`, `x4 = (.9, .1, .9)`: `K8 > 0` (so `J8 < 0`),
`P4 = -.00254 <= 0`, `u . v > 0` (case 1a), `z2 - z0 = (B - A) . u > 0`, `r <= 1`, `w = .94/.806 > 0`, hole row
`-g + w X + (w - 1) i >= 0`.  (Not a CoreRestDomain point, Astra A59 sec. 2.) -/
theorem inst_sec2 :
    let p : ℚ := 806 / 1000; let q : ℚ := 97 / 100; let r : ℚ := 97 / 100
    let a : ℚ := 9 / 10; let b : ℚ := 1 / 10; let c : ℚ := 9 / 10; let g : ℚ := 9 / 10
    let w : ℚ := (q + r - 1) / p
    0 < p * (1 - c) - a * (1 - r) ∧ g * (a - 1) * p + b * q + c * (r - 1) ≤ 0 ∧
      0 < g * p * p + (q - 1) * q + r * (r - 1) ∧ 0 < q - g * p ∧ r ≤ 1 ∧ 0 < w ∧ 0 ≤ -g + w := by
  norm_num

/-! ## The bare Res236W context -/

/-- `J8`: the `B`-coefficient of the normalized outward covector of facet `8 = 346` (frame at `x1`). -/
noncomputable def J8 (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 8, x 2 - x 1⟫ / (-F.f 8 (x 1))

theorem j8_neg_iff (F : S0xFac 9 s0x_S24 x) : J8 F < 0 ↔ ⟪F.N 8, x 2 - x 1⟫ < 0 := by
  have hk : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  unfold J8
  constructor
  · intro h; by_contra hc; push Not at hc; have := div_nonneg hc hk.le; linarith
  · intro h; exact div_neg_of_neg_of_pos h hk

/-- `J8 < 0` gives `K8 > 0` (`A585.nk_id`, `A585.aqbp_pos`). -/
theorem k8_pos (F : S0xFac 9 s0x_S24 x) (hJ : ⟪F.N 8, x 2 - x 1⟫ < 0) : 0 < K8 x := by
  have hk : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hL := A585.aqbp_pos F
  have e := A585.nk_id F
  have : 0 < -F.f 8 (x 1) * K8 x := by unfold K8; nlinarith [mul_neg_of_pos_of_neg hL hJ]
  exact pos_of_mul_pos_right this hk.le

/-- The bare-context facts shared by both cases. -/
theorem h02_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) :
    ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hO : OB1 x := hCR.1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hlam := A20.lam_lt_r F hC.1
  have hg : -⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 2 - x 1⟫ + -⟪x 0 - x 1, x 2 - x 1⟫ :=
    (A46b.gram_strict F hCR hq hr).1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  push Not at hA
  have eu : x 3 - x 6 = A20.a20View F + (1 - A20.a20Lam F) • (x 2 - x 6) := by
    unfold A20.a20View; module
  have hD : 0 < ⟪x 2, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hg hk ⊢; linarith
  rw [eu]; simp only [inner_add_right, real_inner_smul_right]
  nlinarith [mul_pos (sub_pos.2 (lt_of_lt_of_le hlam hr')) hD]

theorem hvD_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : 0 < ⟪x 2 - x 3, x 2 - x 6⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨c1, -⟩ := U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  rw [← hlam]; exact mul_pos (by linarith) hd

theorem h40_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    (1 - oblX0 x 4) * (1 - oblX6 x 3) < oblX6 x 4 * oblX0 x 3 := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have T := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hw4 : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    have := hb.ne'; unfold omega4; field_simp
  have hac : 1 < oblX0 x 4 + oblX6 x 4 := by nlinarith [mul_pos hb hC.2.1]
  have hpr := (A11.pq_pr_gt hCR hq hr).2
  obtain ⟨y0, -, y2⟩ := TailK1aClose.yf_obl F 3
  rw [y0, y2] at hpr
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  rcases le_or_gt 1 (oblX0 x 4) with ha | ha
  · nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hr'), mul_pos hc hp]
  · nlinarith [mul_pos (show 0 < oblX6 x 4 - (1 - oblX0 x 4) by linarith) hp,
      mul_nonneg (sub_nonneg.2 ha.le) (show 0 ≤ oblX0 x 3 - (1 - oblX6 x 3) by linarith)]

/-- The A59 1b depth guards at `u` (both open, see `Guard1b`). -/
def Guard (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ ∧ ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫

/-- **The K8 closer on the bare context**: `P4 <= 0`, `J8 < 0`, and (`z3 > z2` at `u`, or the 1b guards). -/
theorem j8_split (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫) (hP4 : P4 x ≤ 0) (hJ : J8 F < 0)
    (hg : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ Guard x) : Gen.SplitAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hJ' := (j8_neg_iff F).1 hJ
  by_cases huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
  · exact j8a F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) hJ' (h02_of F hCR hq hr hA) hP4 huv
  · push Not at huv
    rcases hg with hg | ⟨h30, h31⟩
    · exact absurd hg (not_lt.2 huv)
    exact j8b F hC.1 hC.2.2.1 hr' (k8_pos F hJ') (h40_of F hCR hq hr) hP4 h30 h31 huv (hvD_of F hCR hq hr)

/-- **The mirror closer** (`J8' = J8 (sym24 F) = ⟪N6, x6 - x1⟫ / (-f6(x1))`, `P5`). -/
theorem j8_split_mirror (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫) (hP5 : P5 x ≤ 0)
    (hJ : J8 (Sym.sym24 F) < 0)
    (hg : 0 < ⟪x 3 - x 6, x 3 - x 2⟫ ∨ Guard (x ∘ Sym.pi24)) : Gen.SplitAny (Sym.sym24 F) := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  exact j8_split (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) hA hP5 hJ hg

/-! ## A60 1a: `0 <= J8` forces `s < 1` (and the mirror `t < 1`) -/

/-- **A60 (2)**: `J8 >= 0` gives `s < 1` (`(1 - s)(p + r - 1) - t (p f - (1 - d)(1 - r)) = -s K8 >= 0`). -/
theorem s_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hJ : 0 ≤ J8 F) : s < 1 := by
  have hk : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hB : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := by
    by_contra h; push Not at h; exact absurd ((j8_neg_iff F).2 h) (not_lt.2 hJ)
  have h1 : 0 ≤ -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) * (-F.f 8 (x 1)) :=
    A585.nk_id F ▸ mul_nonneg (A585.aqbp_pos F).le hB
  have hK : oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3) ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos h hk]
  have H : T24.ResidueRows.Facts (Yf x) s t := T24.ResidueRows.facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have e0 := congrFun H.hx3 0
  have e2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e2
  have z00 : Yf x 0 0 = 1 := by rw [H.hY0]; rfl
  have z02 : Yf x 0 2 = 0 := by rw [H.hY0]; rfl
  rw [z00] at e0
  rw [z02] at e2
  obtain ⟨y30, -, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 4
  rw [← y30, ← y32, ← y40, ← y42] at hK
  have df := A601.df_ge_one hCR hq
  have hpr := (A11.pq_pr_gt hCR hq hr).2
  have hs := H.hs
  have ht := H.ht
  have hp := H.p30
  have hf := H.p52
  have hE : (1 - s) * (Yf x 3 0 + Yf x 3 2 - 1) - t * (Yf x 3 0 * Yf x 5 2 - (1 - Yf x 5 0) * (1 - Yf x 3 2)) =
      -s * (Yf x 3 0 * (1 - Yf x 4 2) - Yf x 4 0 * (1 - Yf x 3 2)) := by
    have hr' : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by linarith
    have hp' : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by linarith
    rw [hr', hp']; ring
  have hpos : 0 < Yf x 3 0 * Yf x 5 2 - (1 - Yf x 5 0) * (1 - Yf x 3 2) := by
    rcases le_or_gt (1 - Yf x 5 0) 0 with hb | hb
    · nlinarith [mul_pos hp hf, mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 hr)]
    · nlinarith [mul_nonneg hp.le (show 0 ≤ Yf x 5 2 - (1 - Yf x 5 0) by linarith),
        mul_pos hb (show 0 < Yf x 3 0 - (1 - Yf x 3 2) by linarith)]
  by_contra hs1; push Not at hs1
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ Yf x 3 0 + Yf x 3 2 - 1 by linarith),
    mul_pos ht hpos, mul_nonneg hs.le (neg_nonneg.2 hK)]

/-- **A60, mirror**: `J8' >= 0` gives `t < 1`. -/
theorem t_lt_one' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hJ : 0 ≤ J8 (Sym.sym24 F)) : t < 1 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  exact s_lt_one (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) hJ

/-! ## Leaf b -/

/-- Root v85 leaf b. -/
def LeafB : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 → False

/-- **Gap (named)**: the 1b depth guards on the bare context with `J8 < 0` and `z3 <= z2` at `u`
(12-17 g1bnum, SAMPLED: without `¬OrientA ∧ ¬OrientB` the row `z0 < z3` fails on 28/547 sampled points, 21 of them
excluded only by Orient -- hence those hypotheses, which `leafB_of` derives.)  (`z0 < z3`: A60 sec. 1b's proof drops the term `q Z2 <= 0` -- the true identity is
`(x3 - x0) . v = (p - 1) Z0 + q Z2 + r Z6`, not `... - (1 - q) Z2` -- so it is open here; `z1 < z3`: not in A59/A60). -/
def Guard1b : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t → Guard x

/-- **The remainder** (Astra A60): both `J` coefficients nonnegative. -/
def LeafBRest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 →
    0 ≤ J8 F → 0 ≤ J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t → False

theorem leafB_of (hG : Guard1b) (h : LeafBRest) : LeafB := by
  intro x F s t hCR hq hr hR hP4 hP5
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  have e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ :=
    fun e => hLx (A20Mirror.a20_lexAny_mirror' F hO hHR hq' ho hR.1 hR.2.1 e)
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have nOr : ∀ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}, CoreRestDomain x F s t →
      ¬ EdgeOrbitMirror.OrientA x s ∧ ¬ EdgeOrbitMirror.OrientB x t := by
    intro x F s t hCR
    have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
    have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
    have hor := fun (ho : EdgeOrbitMirror.OrientA x s ∨ EdgeOrbitMirror.OrientB x t) =>
      (EdgeOrbitMirror.cell1_edge_orbit F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR) hCR.2.2.2.2.1
        hCR.2.2.2.2.2.1 (by linarith) hCR.2.2.2.2.2.2.1 ho).elim hLx (A48b.noSplit_of_dom F hCR)
    exact ⟨fun ho => hor (Or.inl ho), fun ho => hor (Or.inr ho)⟩
  by_cases hJ : J8 F < 0
  · refine A48b.noSplit_of_dom F hCR (j8_split F hCR hq hr e3 hP4 hJ ?_)
    by_cases huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
    · exact Or.inl huv
    · exact Or.inr (hG x F s t hCR hq hr e3 e4 hP4 hJ (not_lt.1 huv) (nOr F hCR).1 (nOr F hCR).2)
  by_cases hJ' : J8 (Sym.sym24 F) < 0
  · refine A48b.noSplit_of_dom (Sym.sym24 F) hCR' (j8_split_mirror F hCR hq hr e4 hP5 hJ' ?_)
    by_cases huv : 0 < ⟪x 3 - x 6, x 3 - x 2⟫
    · exact Or.inl huv
    · exact Or.inr (hG (x ∘ Sym.pi24) (Sym.sym24 F) t s hCR' (by rw [y31]; exact hr)
        (by rw [y32]; exact hq) e4 e3 hP5 hJ' (not_lt.1 huv) (nOr _ hCR').1 (nOr _ hCR').2)
  have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hor := fun (ho : EdgeOrbitMirror.OrientA x s ∨ EdgeOrbitMirror.OrientB x t) =>
    (EdgeOrbitMirror.cell1_edge_orbit F hO (ChainTails3.cbarIn_of_coreRestDomain hCR) hCR.2.2.2.2.1
      hCR.2.2.2.2.2.1 (by linarith) hCR.2.2.2.2.2.2.1 ho).elim hLx (A48b.noSplit_of_dom F hCR)
  exact h x F s t hCR hq hr hR hP4 hP5 (not_lt.1 hJ) (not_lt.1 hJ')
    (s_lt_one F hCR hq hr (not_lt.1 hJ)) (t_lt_one' F hCR hq hr (not_lt.1 hJ')) (fun ho => hor (Or.inl ho))
    (fun ho => hor (Or.inr ho))

end Minimality.A59
