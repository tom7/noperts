module

public import Minimality.SpinQ
public import Minimality.PinchV2

@[expose] public section

/-!
# PinchS: the `#8` pinch hard core `sel1` (`V > 0`, `V' > 0`, `c > r`, `e > q`) by the spin quad certificate

`SpinQ.spinQuad_freeAny24` at the view `w = N + λ M` (`N = x 5 - x 0`, `M = x 4 - x 0`) in the limit `λ → 0+`:
every corner, row and hiding triangle is continuous in `λ`; at `λ = 0` all are strict except the side `5 → 0` of
the hiding triangle `1 5 4` (`x 0` projects onto `x 5`), which is `λ · J` (`J = c e - b f > 0`).  With
`ρ = -det24 x` the corners and triangles at `λ = 0` are scalar facts in the oblique coordinates
(`1 - d`, `f`, `s (c (d + e - 1) - f (a + b - 1))`, `(1 - s) (J - Z)`, `a e + b (1 - d)`, `J`); the ten rim rows
at `λ = 0` are the named input `SpinRows0 x μ T` (affine in `μ, T`, metric).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.PinchS

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree

/-! ## Limit layer -/

theorem ev_pos_cont0 {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < f l :=
  nhdsWithin_le_nhds ((hf.tendsto 0).eventually (lt_mem_nhds h0))

theorem cont_det (A B N M : ℝ³) (ρ : ℝ) :
    Continuous fun l : ℝ => Split.det3 A B (ρ • (N + l • M)) := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fun_prop

theorem cont_row (A Y e N M : ℝ³) (ρ μ T : ℝ) :
    Continuous fun l : ℝ =>
      Split.det3 A (cross (cross e (N + l • M) + μ • e) Y + T • e) (ρ • (N + l • M)) := by
  simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fun_prop

/-- **Spin quad certificate in the limit `λ → 0+`.**  Corners, rows and the triangle sides `1 → 5`, `4 → 1` strict at
`w = N`; the side `5 → 0` by its `M`-derivative. -/
theorem spin_limit24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t ρ μ T : ℝ)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (hJ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hD : 0 < Split.det3 (x 2 - x 1) (x 0 - x 1) (ρ • (x 5 - x 0)))
    (hC : ∀ i : ZMod 6, i ≠ 3 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (x (T24.SF.cB (i - 1)) - x (T24.SF.cB i)) (ρ • (x 5 - x 0)))
    (hout : ∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      (ρ • (x 5 - x 0)))
    (hin : ∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (T24.SF.cB i) - x (T24.SF.cB (i - 1)))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      (ρ • (x 5 - x 0)))
    (hT1 : 0 < Split.det3 (x 5 - x 1) (x 4 - x 1) (ρ • (x 5 - x 0)))
    (hT3 : 0 < Split.det3 (x 1 - x 4) (x 0 - x 4) (ρ • (x 5 - x 0)))
    (hT2 : 0 < Split.det3 (x 5 - x 1) (x 0 - x 1) (ρ • (x 4 - x 0))) :
    Gen.FreeAny x := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  have z0 : ∀ V : ℝ³, x 5 - x 0 + (0 : ℝ) • V = x 5 - x 0 := fun V => by rw [zero_smul, add_zero]
  have eD := ev_pos_cont0 (cont_det (x 2 - x 1) (x 0 - x 1) (x 5 - x 0) (x 4 - x 0) ρ)
    (by simp only [z0]; exact hD)
  have eT1 := ev_pos_cont0 (cont_det (x 5 - x 1) (x 4 - x 1) (x 5 - x 0) (x 4 - x 0) ρ)
    (by simp only [z0]; exact hT1)
  have eT3 := ev_pos_cont0 (cont_det (x 1 - x 4) (x 0 - x 4) (x 5 - x 0) (x 4 - x 0) ρ)
    (by simp only [z0]; exact hT3)
  have eC : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ i : ZMod 6, i ≠ 3 →
      0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i)) (x (T24.SF.cB (i - 1)) - x (T24.SF.cB i))
        (ρ • (x 5 - x 0 + l • (x 4 - x 0))) := by
    refine Filter.eventually_all.2 (fun i => ?_)
    by_cases hi : i = 3
    · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
    · filter_upwards [ev_pos_cont0 (cont_det _ _ (x 5 - x 0) (x 4 - x 0) ρ)
        (by simp only [z0]; exact hC i hi)] with l hl _ using hl
  have eO : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ i : ZMod 6, i ≠ 0 →
      0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
        (cross (cross (x 2 - x 1) (x 5 - x 0 + l • (x 4 - x 0)) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) +
          T • (x 2 - x 1)) (ρ • (x 5 - x 0 + l • (x 4 - x 0))) := by
    refine Filter.eventually_all.2 (fun i => ?_)
    by_cases hi : i = 0
    · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
    · filter_upwards [ev_pos_cont0 (cont_row _ _ (x 2 - x 1) (x 5 - x 0) (x 4 - x 0) ρ μ T)
        (by simp only [z0]; exact hout i hi)] with l hl _ using hl
  have eI : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ i : ZMod 6, i ≠ 1 →
      0 < Split.det3 (x (T24.SF.cB i) - x (T24.SF.cB (i - 1)))
        (cross (cross (x 2 - x 1) (x 5 - x 0 + l • (x 4 - x 0)) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) +
          T • (x 2 - x 1)) (ρ • (x 5 - x 0 + l • (x 4 - x 0))) := by
    refine Filter.eventually_all.2 (fun i => ?_)
    by_cases hi : i = 1
    · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
    · filter_upwards [ev_pos_cont0 (cont_row _ _ (x 2 - x 1) (x 5 - x 0) (x 4 - x 0) ρ μ T)
        (by simp only [z0]; exact hin i hi)] with l hl _ using hl
  have epos : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l := self_mem_nhdsWithin
  obtain ⟨l, hl0, hD', hT1', hT3', hC', hO', hI'⟩ :=
    (epos.and (eD.and (eT1.and (eT3.and (eC.and (eO.and eI)))))).exists
  refine spinQuad_freeAny24 F (x 5 - x 0 + l • (x 4 - x 0)) s t l ρ μ T hx3 hst rfl hJ
    (by nlinarith [mul_pos hl0 hc]) hD' hC' hO' hI' hT1' ?_ hT3'
  have e : Split.det3 (x 5 - x 1) (x 0 - x 1) (ρ • (x 5 - x 0 + l • (x 4 - x 0))) =
      l * Split.det3 (x 5 - x 1) (x 0 - x 1) (ρ • (x 4 - x 0)) := by
    have hN : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [hN]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; exact mul_pos hl0 hT2

/-! ## Oblique layer -/

theorem det3_obl3 (E0 E1 E2 : ℝ³) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ) :
    Split.det3 (a1 • E0 + b1 • E1 + c1 • E2) (a2 • E0 + b2 • E1 + c2 • E2) (a3 • E0 + b3 • E1 + c3 • E2) =
      (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) *
        Split.det3 E0 E1 E2 := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_diffs {o u1 v1 u2 v2 u3 v3 E0 E1 E2 : ℝ³}
    {a1 b1 c1 a1' b1' c1' a2 b2 c2 a2' b2' c2' a3 b3 c3 a3' b3' c3' : ℝ} (ρ : ℝ)
    (h1 : u1 - o = a1 • E0 + b1 • E1 + c1 • E2) (h1' : v1 - o = a1' • E0 + b1' • E1 + c1' • E2)
    (h2 : u2 - o = a2 • E0 + b2 • E1 + c2 • E2) (h2' : v2 - o = a2' • E0 + b2' • E1 + c2' • E2)
    (h3 : u3 - o = a3 • E0 + b3 • E1 + c3 • E2) (h3' : v3 - o = a3' • E0 + b3' • E1 + c3' • E2) :
    Split.det3 (u1 - v1) (u2 - v2) (ρ • (u3 - v3)) =
      ρ * ((a1 - a1') * ((b2 - b2') * (c3 - c3') - (c2 - c2') * (b3 - b3')) -
        (b1 - b1') * ((a2 - a2') * (c3 - c3') - (c2 - c2') * (a3 - a3')) +
        (c1 - c1') * ((a2 - a2') * (b3 - b3') - (b2 - b2') * (a3 - a3'))) * Split.det3 E0 E1 E2 := by
  have e1 : u1 - v1 = (a1 - a1') • E0 + (b1 - b1') • E1 + (c1 - c1') • E2 := by
    rw [show u1 - v1 = (u1 - o) - (v1 - o) by abel, h1, h1']; module
  have e2 : u2 - v2 = (a2 - a2') • E0 + (b2 - b2') • E1 + (c2 - c2') • E2 := by
    rw [show u2 - v2 = (u2 - o) - (v2 - o) by abel, h2, h2']; module
  have e3 : ρ • (u3 - v3) = (ρ * (a3 - a3')) • E0 + (ρ * (b3 - b3')) • E1 + (ρ * (c3 - c3')) • E2 := by
    rw [show u3 - v3 = (u3 - o) - (v3 - o) by abel, h3, h3']; module
  rw [e1, e2, e3, det3_obl3]; ring

/-- Scalar form of a spin row (the form tested in `ps.cc`): with `ν = ρ w`,
`det3 A ((e × w + μ e) × Y + T e) ν = ρ (det3 A e w (T - ⟪w, Y⟫) + μ (⟪A, Y⟫ ⟪e, w⟫ - ⟪A, e⟫ ⟪Y, w⟫))`. -/
theorem spinRow_formula (A Y e w : ℝ³) (ρ μ T : ℝ) :
    Split.det3 A (cross (cross e w + μ • e) Y + T • e) (ρ • w) =
      ρ * (Split.det3 A e w * (T - ⟪w, Y⟫) + μ * (⟪A, Y⟫ * ⟪e, w⟫ - ⟪A, e⟫ * ⟪Y, w⟫)) := by
  simp only [Split.det3, Split.inner3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The ten rim rows of `spinQuad_freeAny24` at `λ = 0` (`w = N = x 5 - x 0`, `ν = -det24 x • N`), motion
`(e × N + μ e) × (y - x 1) + T e`, `e = x 2 - x 1`.  Named input (metric; affine in `μ, T`). -/
def SpinRows0 (x : Fin 7 → ℝ³) (μ T : ℝ) : Prop :=
  (∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      ((-det24 x) • (x 5 - x 0))) ∧
  (∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (T24.SF.cB i) - x (T24.SF.cB (i - 1)))
      (cross (cross (x 2 - x 1) (x 5 - x 0) + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1))
      ((-det24 x) • (x 5 - x 0)))

/-- **Spin limit, type 24, oblique form.**  Corners and triangles at `λ = 0` from `d < 1`, `s < 1`, `Z < J`,
`0 < J` and the type-24 facts; the rows are `SpinRows0`. -/
theorem spin_limit24_obl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t μ T : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t) (hs1 : s < 1)
    (hd1 : oblX0 x 5 < 1)
    (hJ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hJZ : (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4 <
      oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hR : SpinRows0 x μ T) : Gen.FreeAny x := by
  have TT := Minimality.T24.M4.type24OfFac F
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  set d := oblX0 x 5
  set e := oblX2 x 5
  set f := oblX6 x 5
  have ha : 0 < a := TT.X0_pos (v := 4) (by decide)
  have hb : 0 < b := TT.X2_pos (v := 4) (by decide)
  have he : 0 < e := TT.X2_pos (v := 5) (by decide)
  have hf : 0 < f := TT.X6_pos (v := 5) (by decide)
  have h025 := TT.lt025 (v := 4) (by decide)
  have q5 := TT.eq5
  have h24 : det24 x = Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det24, vol3, Split.det3]; ring
  have h24ne : det24 x ≠ 0 := by
    intro h0
    have : c * e - b * f = 0 := by simp only [c, e, b, f, oblX2, oblX6, h0, div_zero]; ring
    linarith
  have hsq : 0 < det24 x ^ 2 := by positivity
  set E0 := x 0 - x 1
  set E1 := x 2 - x 1
  set E2 := x 6 - x 1
  have r4 : x 4 - x 1 = a • E0 + b • E1 + c • E2 := Minimality.T24.Cell.w2oc_rep F 4
  have r5 : x 5 - x 1 = d • E0 + e • E1 + f • E2 := Minimality.T24.Cell.w2oc_rep F 5
  have r0 : x 0 - x 1 = (1 : ℝ) • E0 + (0 : ℝ) • E1 + (0 : ℝ) • E2 := by simp [E0]
  have r1 : x 1 - x 1 = (0 : ℝ) • E0 + (0 : ℝ) • E1 + (0 : ℝ) • E2 := by simp
  have r2 : x 2 - x 1 = (0 : ℝ) • E0 + (1 : ℝ) • E1 + (0 : ℝ) • E2 := by simp [E1]
  have r6 : x 6 - x 1 = (0 : ℝ) • E0 + (0 : ℝ) • E1 + (1 : ℝ) • E2 := by simp [E2]
  have r3 : x 3 - x 1 = (1 + s * (a - 1) + t * (d - 1)) • E0 + (s * b + t * e) • E1 + (s * c + t * f) • E2 := by
    have h : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    rw [h, hx3, show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel,
      show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, r4, r5]
    module
  have c0 : T24.SF.cB 0 = 1 := by decide
  have c1 : T24.SF.cB 1 = 2 := by decide
  have c2 : T24.SF.cB 2 = 5 := by decide
  have c4 : T24.SF.cB 4 = 4 := by decide
  have c5 : T24.SF.cB 5 = 6 := by decide
  have a01 : (0 + 1 : ZMod 6) = 1 := by decide
  have a12 : (1 + 1 : ZMod 6) = 2 := by decide
  have a23 : (2 + 1 : ZMod 6) = 3 := by decide
  have a45 : (4 + 1 : ZMod 6) = 5 := by decide
  have a50 : (5 + 1 : ZMod 6) = 0 := by decide
  have b05 : (0 - 1 : ZMod 6) = 5 := by decide
  have b10 : (1 - 1 : ZMod 6) = 0 := by decide
  have b21 : (2 - 1 : ZMod 6) = 1 := by decide
  have b43 : (4 - 1 : ZMod 6) = 3 := by decide
  have b54 : (5 - 1 : ZMod 6) = 4 := by decide
  have c3 : T24.SF.cB 3 = 3 := by decide
  have hl : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  -- scalar facts
  have k5 : 0 < c * (d + e - 1) - f * (a + b - 1) := by
    have m := mul_lt_mul_of_pos_left h025 hf
    have q5' := congrArg (fun z => z * c) q5
    nlinarith
  refine spin_limit24 F s t (-det24 x) μ T hx3 hst hJ ?_ ?_ hR.1 hR.2 ?_ ?_ ?_
  · -- hD: f
    have k : Split.det3 (x 2 - x 1) (x 0 - x 1) ((-det24 x) • (x 5 - x 0)) = det24 x ^ 2 * f := by
      rw [det3_diffs (-det24 x) r2 r1 r0 r1 r5 r0, ← h24]; ring
    rw [k]; exact mul_pos hsq hf
  · intro i hi
    rcases hl i with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a01, b05, c0, c1, c5]
      have k : Split.det3 (x 2 - x 1) (x 6 - x 1) ((-det24 x) • (x 5 - x 0)) = det24 x ^ 2 * (1 - d) := by
        rw [det3_diffs (-det24 x) r2 r1 r6 r1 r5 r0, ← h24]; ring
      rw [k]; exact mul_pos hsq (by linarith)
    · rw [a12, b10, c0, c1, c2]
      have k : Split.det3 (x 5 - x 2) (x 1 - x 2) ((-det24 x) • (x 5 - x 0)) = det24 x ^ 2 * f := by
        rw [det3_diffs (-det24 x) r5 r2 r1 r2 r5 r0, ← h24]; ring
      rw [k]; exact mul_pos hsq hf
    · rw [a23, b21, c1, c2, c3]
      have k : Split.det3 (x 3 - x 5) (x 2 - x 5) ((-det24 x) • (x 5 - x 0)) =
          det24 x ^ 2 * (s * (c * (d + e - 1) - f * (a + b - 1))) := by
        rw [det3_diffs (-det24 x) r3 r5 r2 r5 r5 r0, ← h24]; ring
      rw [k]; exact mul_pos hsq (mul_pos hs k5)
    · exact absurd rfl hi
    · rw [a45, b43, c3, c4, c5]
      have k : Split.det3 (x 6 - x 4) (x 3 - x 4) ((-det24 x) • (x 5 - x 0)) =
          det24 x ^ 2 * ((1 - s) * ((c * e - b * f) - ((1 - a) * e - (1 - d) * b))) := by
        rw [det3_diffs (-det24 x) r6 r4 r3 r4 r5 r0, ← h24]; ring
      rw [k]; exact mul_pos hsq (mul_pos (by linarith) (by linarith))
    · rw [a50, b54, c0, c4, c5]
      have k : Split.det3 (x 1 - x 6) (x 4 - x 6) ((-det24 x) • (x 5 - x 0)) =
          det24 x ^ 2 * (a * e + b * (1 - d)) := by
        rw [det3_diffs (-det24 x) r1 r6 r4 r6 r5 r0, ← h24]; ring
      rw [k]; exact mul_pos hsq (by nlinarith [mul_pos ha he, mul_pos hb (show 0 < 1 - d by linarith)])
  · have k : Split.det3 (x 5 - x 1) (x 4 - x 1) ((-det24 x) • (x 5 - x 0)) =
        det24 x ^ 2 * (c * e - b * f) := by
      rw [det3_diffs (-det24 x) r5 r1 r4 r1 r5 r0, ← h24]; ring
    rw [k]; exact mul_pos hsq hJ
  · have k : Split.det3 (x 1 - x 4) (x 0 - x 4) ((-det24 x) • (x 5 - x 0)) =
        det24 x ^ 2 * (c * e - b * f) := by
      rw [det3_diffs (-det24 x) r1 r4 r0 r4 r5 r0, ← h24]; ring
    rw [k]; exact mul_pos hsq hJ
  · have k : Split.det3 (x 5 - x 1) (x 0 - x 1) ((-det24 x) • (x 4 - x 0)) =
        det24 x ^ 2 * (c * e - b * f) := by
      rw [det3_diffs (-det24 x) r5 r1 r0 r1 r4 r0, ← h24]; ring
    rw [k]; exact mul_pos hsq hJ

/-! ## Compositions on `CoreRestDomain` -/

/-- The named inputs of the spin limit (quad coefficient `s` of `x 4`): `s < 1`, `d < 1`, `J > 0`, `Z < J`
(`Z = (1 - a) e - (1 - d) b`, `J = c e - b f`) and the rows `SpinRows0` at some `μ, T`. -/
def SpinNamed (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s < 1 ∧ oblX0 x 5 < 1 ∧ 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 ∧
    (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4 <
      oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 ∧
    ∃ μ T : ℝ, SpinRows0 x μ T

/-- **`pinch_spin_freeAny`** (orientation as given, no sign condition on `V`, `c - r`, `Q`). -/
theorem pinch_spin_freeAny {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t) (h : SpinNamed x s) : False := by
  obtain ⟨_, _, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  obtain ⟨hs1, hd1, hJ, hJZ, μ, T, hR⟩ := h
  exact hF (spin_limit24_obl F hx3 hs (by linarith) hs1 hd1 hJ hJZ hR)

/-- **Mirror orientation** (`x ∘ pi24`; the quad coefficient of the mirrored `x 4` is `t`). -/
theorem pinch_spin_freeAny_mir {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (h : SpinNamed (x ∘ Minimality.T24.Sym.pi24) t) : False := by
  obtain ⟨_, _, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  obtain ⟨hs1, hd1, hJ, hJZ, μ, T, hR⟩ := h
  exact hF (Minimality.PinchV.freeAny_of_comp_pi24
    (spin_limit24_obl G hx3' ht (by linarith) hs1 hd1 hJ hJZ hR))

/-- **`pinch_sel1_freeAny`**: on `sel1`, `c > r` gives `s < 1` and `Z > 0` gives `J > Z > 0`; the named inputs
are `d < 1`, `Z < J` and the rows. -/
theorem pinch_sel1_freeAny {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hrc : oblX6 x 3 < oblX6 x 4)
    (hZ : 0 < (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4)
    (hd1 : oblX0 x 5 < 1)
    (hJZ : (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4 <
      oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hR : ∃ μ T : ℝ, SpinRows0 x μ T) : False := by
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have TT := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := TT.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := TT.X6_pos (v := 4) (by decide)
  obtain ⟨-, -, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hx3
  have hs1 : s < 1 := by
    have : s * oblX6 x 4 < oblX6 x 4 := by nlinarith [mul_pos ht hf]
    nlinarith
  exact pinch_spin_freeAny hCR ⟨hs1, hd1, by linarith, hJZ, hR⟩

end Minimality.PinchS
