module

public import Minimality.A20OrbitMirror
public import Minimality.A584
public import Minimality.MidG0SeamT1B
public import Minimality.GenericLeaves
public import Minimality.SplitRows

@[expose] public section

set_option autoImplicit false

/-!
# Edge-05 orbit (Astra A20 sec. 2, A23 sec. 2): rim `1-2-5-3-4-6`, view `N = x5 - x0`, tilt `x1 - x0`

* facet signs at `(N, x1 - x0)` (one lemma per facet);
* `lexAny_edge_B`, `lexAny_edge_A` (the two LexAny branches), `splitAny_edge` (edge `1-2`, corner `4`);
* `edge_orbit_any`: `E ≤ z4` or `E > z4` dichotomy, with the A20 (8) enlargement.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.H24K.SAT Minimality.LexCell Minimality.A584

namespace Minimality.EdgeOrbit

variable {x : Fin 7 → ℝ³}

/-! ### Facet signs at `N = x5 - x0` and tilt `W = x1 - x0` -/

theorem eo_n0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]

theorem eo_n1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]

theorem eo_n4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]

theorem eo_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring

theorem eo_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  rw [← F.hN, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring

theorem eo_n6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
  rw [← F.hN, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]

/-- facet `126` is up iff `d < 1` (`d = oblX0 x 5`). -/
theorem eo_n5 (F : S0xFac 9 s0x_S24 x) (hd : oblX0 x 5 < 1) : 0 < ⟪F.N 5, x 5 - x 0⟫ := by
  have e5 := Minimality.T24.M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  rw [← F.hN, e5]
  nlinarith [mul_pos (sub_pos.2 hd) (neg_pos.2 (F.neg 5 0 (by decide)))]

/-- facet `236` is up (`ω3 > 0`, `e, f > 0`, `d < 1`). -/
theorem eo_n7 (F : S0xFac 9 s0x_S24 x) (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x)
    (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e5 := Minimality.T24.M4.fac_eval F 7 5
  have e3 := Minimality.T24.M4.fac_eval F 7 3
  have q3 := Minimality.T24.M4.eq3 F
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5 e3
  rw [F.zero 7 3 (by decide)] at e3
  have h1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  -- p (f0 - f1) = ω p f1
  have key : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have : oblX0 x 3 * (F.f 7 (x 0) - F.f 7 (x 1) - omega3 x * F.f 7 (x 1)) = 0 := by
      nlinarith [q3, e3]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  rw [← F.hN, e5]
  nlinarith [mul_pos (mul_pos (sub_pos.2 hd) hω) (neg_pos.2 h1), mul_pos (add_pos he hf) (neg_pos.2 h1)]

/-- facet `346` is up (`s < 1`, `t > 0`, lemma M). -/
theorem eo_n8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
  have e := congrArg (fun w => ⟪F.N 8, w⟫) hM
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [← F.hN 8 (x 3) (x 0), ← F.hN 8 (x 4) (x 0), ← F.hN 8 (x 5) (x 0), F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at e
  have h0 := F.neg 8 0 (by decide)
  rw [← F.hN]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 h0)]

theorem wo_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]

theorem wo_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 1 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

/-- The up set `{5,6,7,8}`. -/
def UEO : Finset (Fin 9) := {5, 6, 7, 8}
def DEO : Finset (Fin 9) := {0, 1, 2, 3, 4}

/-- The rim `1-2-5-3-4-6`. -/
def rimEO : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

theorem rimEO_inj : Function.Injective rimEO := by
  intro i j h
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hZ j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [rimEO]

theorem rimEO_cyc : S0xCycUD s0x_S24 rimEO UEO DEO := by
  unfold UEO DEO; decide +kernel

theorem rimEO_cycOK : S0xCycOK s0x_S24 rimEO (fun t => decide (t ∈ UEO)) := by
  unfold UEO; decide +kernel

/-- All nine facings at `(N, W)`: up facets lex-positive, down facets lex-negative. -/
theorem facing_ok (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) :
    (∀ t' ∈ UEO, LexPos3 ⟪F.N t', x 5 - x 0⟫ ⟪F.N t', x 1 - x 0⟫ ⟪F.N t', 0⟫) ∧
    (∀ t' ∈ DEO, LexPos3 (-⟪F.N t', x 5 - x 0⟫) (-⟪F.N t', x 1 - x 0⟫) (-⟪F.N t', 0⟫)) := by
  constructor
  · intro t' ht'
    simp only [UEO, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact Or.inl (eo_n5 F hd)
    · exact Or.inl (eo_n6 F)
    · exact Or.inl (eo_n7 F hd hω he hf)
    · exact Or.inl (eo_n8 F ht hs1 hM)
  · intro t' ht'
    simp only [DEO, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (eo_n0 F))
    · exact Or.inl (neg_pos.2 (eo_n1 F))
    · exact Or.inr ⟨by rw [eo_n2 F, neg_zero], Or.inl (neg_pos.2 (wo_n2 F))⟩
    · exact Or.inr ⟨by rw [eo_n3 F, neg_zero], Or.inl (neg_pos.2 (wo_n3 F))⟩
    · exact Or.inl (neg_pos.2 (eo_n4 F))

/-- the same facings in the `h21b_LP` form of `S0xFacOK`. -/
theorem facingOK (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) :
    S0xFacOK F (fun t' => decide (t' ∈ UEO)) (x 5 - x 0) (x 1 - x 0) := by
  obtain ⟨hU, hD⟩ := facing_ok F ht hs1 hM hd hω he hf
  intro t'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hU t' (by simpa using h)
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)
  · have hm : t' ∈ DEO := by
      have : t' ∉ UEO := by simpa using h
      revert this; revert t'; decide
    have := hD t' hm
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)

/-! ### Depths -/

theorem z3_formula {s t : ℝ} (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3, x 5 - x 0⟫ - ⟪x 4, x 5 - x 0⟫ =
      t * (⟪x 5, x 5 - x 0⟫ - ⟪x 4, x 5 - x 0⟫) + (s + t - 1) * (⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫) := by
  have e := congrArg (fun w => ⟪w, x 5 - x 0⟫) hM
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at e
  linear_combination e

theorem z3_formula' {s t : ℝ} (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫ =
      s * (⟪x 4, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) + (s + t - 1) * (⟪x 5, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫) := by
  have e := congrArg (fun w => ⟪w, x 5 - x 0⟫) hM
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at e
  linear_combination e

theorem z50_pos (F : S0xFac 9 s0x_S24 x) : ⟪x 0, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have := real_inner_self_pos.2 h
  rw [inner_sub_left] at this
  linarith

/-- the rim `RobUniLex`, max at `5, 3`: `z1<z2<z5`, `z1<z6<z4<z3`. -/
theorem robLex_B (z : ZMod 6 → ℝ × ℝ × ℝ) (h01 : (z 0).1 < (z 1).1) (h12 : (z 1).1 < (z 2).1)
    (h05 : (z 0).1 < (z 5).1) (h54 : (z 5).1 < (z 4).1) (h43 : (z 4).1 < (z 3).1) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(0, 1)], [(1, 2)], [(0, 5)], [(5, 4)], [(4, 3)]]
    ⟨Or.inl (sub_pos.2 h01), Or.inl (sub_pos.2 h12), Or.inl (sub_pos.2 h05), Or.inl (sub_pos.2 h54),
      Or.inl (sub_pos.2 h43)⟩ (by decide)

/-- the rim `RobUniLex`, max at `3, 4`: `z1<z2<z5<z3`, `z1<z6<z4`. -/
theorem robLex_A (z : ZMod 6 → ℝ × ℝ × ℝ) (h01 : (z 0).1 < (z 1).1) (h12 : (z 1).1 < (z 2).1)
    (h23 : (z 2).1 < (z 3).1) (h05 : (z 0).1 < (z 5).1) (h54 : (z 5).1 < (z 4).1) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(0, 1)], [(1, 2)], [(2, 3)], [(0, 5)], [(5, 4)]]
    ⟨Or.inl (sub_pos.2 h01), Or.inl (sub_pos.2 h12), Or.inl (sub_pos.2 h23), Or.inl (sub_pos.2 h05),
      Or.inl (sub_pos.2 h54)⟩ (by decide)


/-! ### The `K` values: `det3 (P, E1, N) = K(P) * det3 (E0, E1, E2)` -/

/-- `K(v) = f X0(v) + u X6(v)`, `f = oblX6 x 5`, `u = 1 - oblX0 x 5`. -/
noncomputable def kk (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  oblX6 x 5 * oblX0 x v + (1 - oblX0 x 5) * oblX6 x v

theorem det3_kk (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    Minimality.Split.det3 (x v - x w) (x 2 - x 1) (x 5 - x 0) =
      (kk x v - kk x w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : ∀ v w : Fin 7, x v - x w = (oblX0 x v - oblX0 x w) • (x 0 - x 1) +
      (oblX2 x v - oblX2 x w) • (x 2 - x 1) + (oblX6 x v - oblX6 x w) • (x 6 - x 1) := by
    intro v w
    have h1 := T.rep v
    have h2 := T.rep w
    calc x v - x w = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
          (x 1 + oblX0 x w • (x 0 - x 1) + oblX2 x w • (x 2 - x 1) + oblX6 x w • (x 6 - x 1)) := by
          rw [← h1, ← h2]
      _ = _ := by module
  rw [hrep v w, hrep 5 0, T.oblX0_zero', Type24.oblX2_zero' (x := x), Type24.oblX6_zero (x := x)]
  unfold kk
  simp only [Minimality.Split.det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem kk_one : kk x 1 = 0 := by
  unfold kk; simp [oblX0, oblX6, vol3]

theorem kk_two (F : S0xFac 9 s0x_S24 x) : kk x 2 = 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  unfold kk; rw [Type24.oblX0_two (x := x), Type24.oblX6_two (x := x)]; ring

theorem kk_six (F : S0xFac 9 s0x_S24 x) : kk x 6 = 1 - oblX0 x 5 := by
  have T := Minimality.T24.M4.type24OfFac F
  unfold kk; rw [Type24.oblX0_six (x := x), T.oblX6_six]; ring

theorem det3_ne (F : S0xFac 9 s0x_S24 x) :
    Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have h := (Minimality.T24.M4.type24OfFac F).det_ne
  have e : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
    simp only [det24, vol3, Minimality.Split.det3]; ring
  rw [e]; exact h

/-- the letters `V = u c - D f`. -/
noncomputable def VV (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5

theorem kk_diffs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    kk x 5 - kk x 2 = oblX6 x 5 ∧ kk x 3 - kk x 5 = s * VV x ∧ kk x 4 - kk x 3 = (1 - s) * VV x ∧
      kk x 6 - kk x 4 = (1 - oblX0 x 5) - oblX6 x 5 - VV x ∧ kk x 1 - kk x 6 = -(1 - oblX0 x 5) := by
  obtain ⟨m0, -, m6⟩ := lemM3 F hs ht hM
  have k2 := kk_two F
  have k6 := kk_six F
  have k1 := kk_one (x := x)
  unfold kk VV at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 : ℝ) * k2
  · linear_combination (oblX6 x 5) * m0 + (1 - oblX0 x 5) * m6
  · linear_combination (-(oblX6 x 5)) * m0 - (1 - oblX0 x 5) * m6
  · linear_combination k6
  · linear_combination k1 - k6

theorem rowPosEO {δ d κ : ℝ} (hδ : δ ≠ 0) (h : 0 < d * κ) : 0 < δ * (d * (κ * δ)) := by
  have : δ * (d * (κ * δ)) = δ ^ 2 * (d * κ) := by ring
  rw [this]; exact mul_pos (by positivity) h

theorem rowfin (F : S0xFac 9 s0x_S24 x) (vi vi1 vj : Fin 7)
    (h : 0 < (⟪x vj, x 5 - x 0⟫ - ⟪x 4, x 5 - x 0⟫) * (kk x vi1 - kk x vi)) :
    0 < Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      (⟪x vj - x 4, x 5 - x 0⟫ * Minimality.Split.det3 (x vi1 - x vi) (x 2 - x 1) (x 5 - x 0)) := by
  rw [det3_kk F, inner_sub_left]
  exact rowPosEO (det3_ne F) h

/-- **Split rows** at `N = x5 - x0` on the rim `1-2-5-3-4-6`, edge `1-2`, corner `4`. -/
theorem splitRows_edge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf : 0 < oblX6 x 5) (hV : 0 < VV x) (hFV : 1 - oblX0 x 5 < oblX6 x 5 + VV x)
    (hu : oblX0 x 5 < 1)
    (d2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (d5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (d6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) :
    SplitRows (fun i => x (rimEO i)) (x 5 - x 0) 0 4
      (Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
  obtain ⟨k12, k53, k34, k46, k61⟩ := kk_diffs F hs ht hM
  have p1 : 0 < kk x 5 - kk x 2 := by rw [k12]; exact hf
  have p2 : 0 < kk x 3 - kk x 5 := by rw [k53]; exact mul_pos hs hV
  have p3 : 0 < kk x 4 - kk x 3 := by rw [k34]; exact mul_pos (sub_pos.2 hs1) hV
  have n4 : kk x 6 - kk x 4 < 0 := by rw [k46]; linarith
  have n5 : kk x 1 - kk x 6 < 0 := by rw [k61]; linarith
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  intro i j hi hj hjc
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rcases hj with rfl | rfl
    · exact rowfin F 2 5 2 (mul_pos (sub_pos.2 d2) p1)
    · exact rowfin F 2 5 5 (mul_pos (sub_pos.2 d5) p1)
  · rcases hj with rfl | rfl
    · exact rowfin F 5 3 5 (mul_pos (sub_pos.2 d5) p2)
    · exact rowfin F 5 3 3 (mul_pos (sub_pos.2 d3) p2)
  · rcases hj with rfl | rfl
    · exact rowfin F 3 4 3 (mul_pos (sub_pos.2 d3) p3)
    · exact absurd (by decide) hjc
  · rcases hj with rfl | rfl
    · exact absurd rfl hjc
    · exact rowfin F 4 6 6 (mul_pos_of_neg_of_neg (sub_neg.2 d6) n4)
  · rcases hj with rfl | rfl
    · exact rowfin F 6 1 6 (mul_pos_of_neg_of_neg (sub_neg.2 d6) n5)
    · exact rowfin F 6 1 1 (mul_pos_of_neg_of_neg (sub_neg.2 d1) n5)

/-! ### The two leaves -/

/-- **(2) LexAny, max at `5, 3`**: `z1<z2<z5`, `z1<z6<z4<z3`. -/
theorem lexAny_edge_B (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (h12 : ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (h16 : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) (h64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (h43 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨hU, hD⟩ := facing_ok F ht hs1 hM hd hω he hf
  exact ⟨6, inferInstance, rimEO, UEO, DEO, x 5 - x 0, x 1 - x 0, 0, by norm_num, rimEO_inj, rimEO_cyc,
    hU, hD, robLex_B _ h12 h25 h16 h64 h43⟩

/-- **(2') LexAny, max at `3, 4`**: `z1<z2<z5<z3`, `z1<z6<z4`. -/
theorem lexAny_edge_A (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (h12 : ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (h53 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫)
    (h16 : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) (h64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) :
    Gen.LexAny F := by
  obtain ⟨hU, hD⟩ := facing_ok F ht hs1 hM hd hω he hf
  exact ⟨6, inferInstance, rimEO, UEO, DEO, x 5 - x 0, x 1 - x 0, 0, by norm_num, rimEO_inj, rimEO_cyc,
    hU, hD, robLex_A _ h12 h25 h53 h16 h64⟩

/-- **(3) SplitAny** (edge `1-2`, corner `4`): `z2, z5, z3 > z4 > z6, z1`. -/
theorem splitAny_edge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (hV : 0 < VV x) (hFV : 1 - oblX0 x 5 < oblX6 x 5 + VV x)
    (d2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (d5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (d6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) : Gen.SplitAny F :=
  ⟨6, inferInstance, rimEO, fun t' => decide (t' ∈ UEO), x 5 - x 0, x 1 - x 0, 0, 4,
    Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1), by norm_num, rimEO_inj, rimEO_cycOK,
    facingOK F ht hs1 hM hd hω he hf, by decide, by decide,
    splitRows_edge F hs ht hs1 hM hf hV hFV hd d2 d5 d3 d6 d1⟩

/-- **(2)+(3), the A20 section 2 dichotomy** with the (8) enlargement `z5 > z4 ∨ z5 > z2`.
Depth region: `z2 > z1`, `z6 > z1`, `z4 > z6`, `z4 > z0`. -/
theorem edge_orbit_any (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hst : 0 < s + t - 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (hV : 0 < VV x) (hFV : 1 - oblX0 x 5 < oblX6 x 5 + VV x)
    (hE : ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (hB : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫)
    (h64 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) (h40 : ⟪x 0, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (h5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  have z50 := z50_pos F
  have f1 := z3_formula hM
  have f2 := z3_formula' hM
  by_cases hc : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫
  · have h43 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
      nlinarith [mul_pos ht (sub_pos.2 hc), mul_pos hst (sub_pos.2 h40)]
    by_cases hc2 : ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 4, x 5 - x 0⟫
    · exact Or.inl (lexAny_edge_B F ht hs1 hM hd hω he hf hE (lt_of_le_of_lt hc2 hc) hB h64 h43)
    · push Not at hc2
      exact Or.inr (splitAny_edge F hs ht hs1 hM hd hω he hf hV hFV hc2 hc h43 h64 (by linarith))
  · push Not at hc
    have h25 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := h5.resolve_left (not_lt.2 hc)
    have h53 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
      nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc), mul_pos hst (sub_pos.2 z50)]
    exact Or.inl (lexAny_edge_A F ht hs1 hM hd hω he hf hE h25 h53 hB h64)

/-! ### A23 orientation rule (11), pure form -/

/-- **A23 (9)+(10) => (11)**: with `Δ = C - F - B6`, `Δ' = C - F' - B6'`, `Δ + Δ' > 0`,
`W > F' + B6'`, `W' > F + B6` and `W + W' - 2C = |M - N|² > 0`, one of the two orientations has
`Δ > 0 ∧ W > C` (resp. `Δ' > 0 ∧ W' > C`), i.e. `z4 > z6` and `z5 > z4`. -/
theorem orientation_rule {C F B F' B' W W' : ℝ} (h9 : 0 < (C - F - B) + (C - F' - B'))
    (h10 : F' + B' < W) (h10' : F + B < W') (hn : 0 < W + W' - 2 * C) :
    (0 < C - F - B ∧ C < W) ∨ (0 < C - F' - B' ∧ C < W') := by
  rcases lt_or_ge 0 (C - F - B) with h | h
  · rcases lt_or_ge C W with h2 | h2
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · have h' : 0 < C - F' - B' := by linarith
    rcases lt_or_ge C W' with h2 | h2
    · exact Or.inr ⟨h', h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

end Minimality.EdgeOrbit
