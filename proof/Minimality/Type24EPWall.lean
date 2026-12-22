module

public import Minimality.Type24RayQuad
public import Minimality.SplitLeaf
public import Minimality.EdgePlane
public import Minimality.GenericLeaves
public import Minimality.Type24HoleAtlas

/-!
# EU: Edge-Plane at the wall view `w0` of the hidden-cap cone

Merge Hydrogen Task EU.  Credit: Hydrogen Task EU (nopertz branch eu-work 05290fe3); spec nopert229 tools/genleaves/runs/epderive/SPEC.md
(EPDERIVE: fires on 650 of 1034 no-C points).  Uses `Minimality.Split.edgePlaneSpin` and `freeAt_of_edgePlane`.

Rim `0.4.6.2.5` (or its reverse `0.5.2.6.4` when negatively oriented at `w0`), edge `a = {6, 2}`
(index `2` in either orientation).  In the corner frame at vertex `1`:
`w0 := (1 + 2 ω5 + ω4 ω5) e_b + (1 + 2 ω4 + ω4 ω5) e_c`,
tilted to `w_eps := eps • (x 0 - x 1) + w0` for small `eps > 0`.

At `w0`, facet `126` is edge-on (`Split.det3 (x 2 - x 6) (x 1 - x 6) w0 = 0`), and `x 1` lies strictly on
the segment `[x 2, x 6]` in the projection along `w0` because both `e_b` and `e_c` coordinates of
`w0` are positive under `CbarIn x`.  Thus:
- `H0` (strict rim at `w0` for `m ≠ 1`, including `m = 3`) automatically implies strictness of
  vertex `1` on the four non-`a` edges at `w0`;
- `H1` (`0 < Split.det3 d (x 1 - X a) (x 0 - x 1)`) gives strictness of vertex `1` on edge `a` at `w_eps`
  for every `eps > 0`;
- `hidden_of_strictPentagon` gives `HiddenInTriangles` for both `x 1` and `x 3` at `w_eps`;
- `H2` and `H3` (vertex form of Edge-Plane with `(α, μ, s) = σ • (r₁ × r₂)`) persist to `w_eps` by
  continuity, yielding `FreeAt (univ.image x) (eps • (x 0 - x 1) + w0 x)` and `IsRupert (univ.image x)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.T24.SAT Minimality.Split

namespace Minimality.T24.EU

/-! ## Perturbing a vertex solution of the Edge-Plane rows into a strict one -/

/-! ## Pentagon `HiddenInTriangles` lemma (no diagonal non-degeneracy needed) -/

private theorem plucker_det3 (u1 u2 u3 v w : ℝ³) :
    Split.det3 u1 u2 w * Split.det3 u3 v w - Split.det3 u1 u3 w * Split.det3 u2 v w = Split.det3 u1 v w * Split.det3 u3 u2 w := by
  simp only [Split.det3]; ring

private lemma zmod5_add2_ne (i : ZMod 5) : i + 2 ≠ i := by revert i; decide
private lemma zmod5_add2_ne_add1 (i : ZMod 5) : i + 2 ≠ i + 1 := by revert i; decide
private lemma zmod5_ne_add2 (i : ZMod 5) : i ≠ i + 2 := by revert i; decide
private lemma zmod5_ne_add3 (i : ZMod 5) : i ≠ i + 2 + 1 := by revert i; decide

private lemma zmod5_add2_ne_add4 (i : ZMod 5) : i + 2 ≠ i + 4 := by revert i; decide
private lemma zmod5_add2_ne_add5 (i : ZMod 5) : i + 2 ≠ i + 4 + 1 := by revert i; decide
private lemma zmod5_add3_add2 (i : ZMod 5) : i + 3 + 2 = i := by revert i; decide
private lemma zmod5_add4_add1 (i : ZMod 5) : i + 4 + 1 = i := by revert i; decide
private lemma zmod5_add2_add1 (i : ZMod 5) : i + 2 + 1 = i + 3 := by revert i; decide

private theorem hidden_of_strictPentagon {p : ZMod 5 → ℝ³} {w y : ℝ³}
    (hcvx : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → 0 < Split.det3 (p (i + 1) - p i) (p j - p i) w)
    (hin : ∀ i : ZMod 5, 0 < Split.det3 (p (i + 1) - p i) (y - p i) w) :
    ∃ a b c : ZMod 5,
      0 < Split.det3 (p b - p a) (p c - p a) w ∧ 0 < Split.det3 (p b - p a) (y - p a) w ∧
      0 < Split.det3 (p c - p b) (y - p b) w ∧ 0 < Split.det3 (p a - p c) (y - p c) w := by
  set d : ZMod 5 → ℝ := fun i => Split.det3 (p (i + 2) - p i) (y - p i) w
  by_cases hneg : ∃ i : ZMod 5, d i < 0
  · obtain ⟨i, hi⟩ := hneg
    have h11 : (i + 1 + 1 : ZMod 5) = i + 2 := by ring
    have hin1 := hin (i + 1)
    rw [h11] at hin1
    refine ⟨i, i + 1, i + 2, hcvx i (i + 2) (zmod5_add2_ne i) (zmod5_add2_ne_add1 i),
      hin i, hin1, ?_⟩
    have hflip : Split.det3 (p i - p (i + 2)) (y - p (i + 2)) w = -d i := by
      dsimp [d]; simp only [Split.det3, PiLp.sub_apply]; ring
    rw [hflip]; linarith
  push Not at hneg
  have hzero_imp : ∀ i : ZMod 5, d i = 0 → 0 < d (i + 2) ∧ 0 < d (i + 3) := by
    intro i hi0
    have h1 := hcvx i (i + 2) (zmod5_add2_ne i) (zmod5_add2_ne_add1 i)
    have h2 : 0 < Split.det3 (p (i + 2) - p i) (p (i + 3) - p i) w := by
      have hcv := hcvx (i + 2) i (zmod5_ne_add2 i) (zmod5_ne_add3 i)
      rw [show Split.det3 (p (i + 2) - p i) (p (i + 3) - p i) w =
          Split.det3 (p (i + 2 + 1) - p (i + 2)) (p i - p (i + 2)) w by
        rw [show i + 2 + 1 = i + 3 by ring]
        simp only [Split.det3, PiLp.sub_apply]; ring]
      exact hcv
    have h3 := hin i
    have hpl := plucker_det3 (p (i + 2) - p i) (p (i + 1) - p i) (y - p i) (p (i + 3) - p i) w
    have hd0 : Split.det3 (p (i + 2) - p i) (y - p i) w = 0 := hi0
    rw [hd0, zero_mul, sub_zero] at hpl
    have hdet_eq : Split.det3 (p (i + 2) - p i) (p (i + 1) - p i) w =
        -Split.det3 (p (i + 1) - p i) (p (i + 2) - p i) w := by
      simp only [Split.det3]; ring
    have hy_eq : Split.det3 (y - p i) (p (i + 3) - p i) w = d (i + 3) := by
      dsimp [d]; rw [zmod5_add3_add2 i]
      simp only [Split.det3, PiLp.sub_apply]; ring
    have hy1_eq : Split.det3 (y - p i) (p (i + 1) - p i) w = -Split.det3 (p (i + 1) - p i) (y - p i) w := by
      simp only [Split.det3]; ring
    rw [hdet_eq, hy_eq, hy1_eq] at hpl
    have hmul : Split.det3 (p (i + 1) - p i) (p (i + 2) - p i) w * d (i + 3) =
        Split.det3 (p (i + 2) - p i) (p (i + 3) - p i) w * Split.det3 (p (i + 1) - p i) (y - p i) w := by
      linarith
    have hd3 : 0 < d (i + 3) := by
      have hrhs : 0 < Split.det3 (p (i + 2) - p i) (p (i + 3) - p i) w *
          Split.det3 (p (i + 1) - p i) (y - p i) w := mul_pos h2 h3
      rw [← hmul] at hrhs
      exact pos_of_mul_pos_right hrhs h1.le
    -- Similarly d (i + 2) > 0 via Plucker at p (i + 2):
    have h1' : 0 < Split.det3 (p (i + 2 + 1) - p (i + 2)) (p i - p (i + 2)) w :=
      hcvx (i + 2) i (zmod5_ne_add2 i) (zmod5_ne_add3 i)
    have h2' : 0 < Split.det3 (p (i + 4) - p (i + 2)) (p i - p (i + 2)) w := by
      have hcv := hcvx (i + 4) (i + 2) (zmod5_add2_ne_add4 i) (zmod5_add2_ne_add5 i)
      rw [zmod5_add4_add1 i] at hcv
      have : Split.det3 (p (i + 4) - p (i + 2)) (p i - p (i + 2)) w =
          Split.det3 (p i - p (i + 4)) (p (i + 2) - p (i + 4)) w := by
        simp only [Split.det3, PiLp.sub_apply]; ring
      rw [this]; exact hcv
    have h3' : 0 < Split.det3 (p (i + 2 + 1) - p (i + 2)) (y - p (i + 2)) w := hin (i + 2)
    have hpl' := plucker_det3 (p i - p (i + 2)) (p (i + 3) - p (i + 2)) (y - p (i + 2))
      (p (i + 4) - p (i + 2)) w
    have hd0' : Split.det3 (p i - p (i + 2)) (y - p (i + 2)) w = 0 := by
      have : Split.det3 (p i - p (i + 2)) (y - p (i + 2)) w = -d i := by
        dsimp [d]; simp only [Split.det3, PiLp.sub_apply]; ring
      rw [this, hi0, neg_zero]
    rw [hd0', zero_mul, sub_zero] at hpl'
    have hdet_eq' : Split.det3 (p i - p (i + 2)) (p (i + 3) - p (i + 2)) w =
        -Split.det3 (p (i + 2 + 1) - p (i + 2)) (p i - p (i + 2)) w := by
      rw [zmod5_add2_add1 i]; simp only [Split.det3]; ring
    have h4_eq : Split.det3 (y - p (i + 2)) (p (i + 4) - p (i + 2)) w = -d (i + 2) := by
      dsimp [d]; rw [show i + 2 + 2 = i + 4 by ring]
      simp only [Split.det3]; ring
    have h5_eq : Split.det3 (y - p (i + 2)) (p (i + 3) - p (i + 2)) w =
        -Split.det3 (p (i + 2 + 1) - p (i + 2)) (y - p (i + 2)) w := by
      rw [zmod5_add2_add1 i]; simp only [Split.det3]; ring
    have h6_eq : Split.det3 (p i - p (i + 2)) (p (i + 4) - p (i + 2)) w =
        -Split.det3 (p (i + 4) - p (i + 2)) (p i - p (i + 2)) w := by
      simp only [Split.det3]; ring
    rw [hdet_eq', h4_eq, h5_eq, h6_eq] at hpl'
    have hmul' : Split.det3 (p (i + 2 + 1) - p (i + 2)) (p i - p (i + 2)) w * d (i + 2) =
        Split.det3 (p (i + 4) - p (i + 2)) (p i - p (i + 2)) w *
          Split.det3 (p (i + 2 + 1) - p (i + 2)) (y - p (i + 2)) w := by
      linarith
    have hd2 : 0 < d (i + 2) := by
      have hrhs : 0 < Split.det3 (p (i + 4) - p (i + 2)) (p i - p (i + 2)) w *
          Split.det3 (p (i + 2 + 1) - p (i + 2)) (y - p (i + 2)) w := mul_pos h2' h3'
      rw [← hmul'] at hrhs
      exact pos_of_mul_pos_right hrhs h1'.le
    exact ⟨hd2, hd3⟩
  have hpair : ∃ i : ZMod 5, 0 < d i ∧ 0 < d (i + 3) := by
    by_cases h0 : d 0 = 0
    · obtain ⟨h2, h3⟩ := hzero_imp 0 h0
      by_cases h4 : d 4 = 0
      · obtain ⟨h1, _⟩ := hzero_imp 4 h4
        rw [show (4 + 2 : ZMod 5) = 1 from rfl] at h1
        exact ⟨3, by simpa using h3, h1⟩
      · exact ⟨4, lt_of_le_of_ne (hneg 4) (Ne.symm h4),
          by rw [show (4 + 3 : ZMod 5) = 0 + 2 from rfl]; exact h2⟩
    · have h0_pos : 0 < d 0 := lt_of_le_of_ne (hneg 0) (Ne.symm h0)
      by_cases h3 : d 3 = 0
      · obtain ⟨h0', h1⟩ := hzero_imp 3 h3
        by_cases h2 : d 2 = 0
        · obtain ⟨h4, _⟩ := hzero_imp 2 h2
          rw [show (3 + 3 : ZMod 5) = 1 from rfl] at h1
          rw [show (2 + 2 : ZMod 5) = 4 from rfl] at h4
          exact ⟨1, h1, h4⟩
        · rw [show (3 + 2 : ZMod 5) = 0 from rfl] at h0'
          exact ⟨2, lt_of_le_of_ne (hneg 2) (Ne.symm h2), h0'⟩
      · exact ⟨0, h0_pos, lt_of_le_of_ne (hneg 3) (Ne.symm h3)⟩
  obtain ⟨i, hi, hi3⟩ := hpair
  have hcv := hcvx (i + 2) i (zmod5_ne_add2 i) (zmod5_ne_add3 i)
  rw [zmod5_add2_add1 i] at hcv
  have hin2 := hin (i + 2)
  rw [zmod5_add2_add1 i] at hin2
  dsimp [d] at hi3
  rw [zmod5_add3_add2 i] at hi3
  refine ⟨i, i + 2, i + 3, ?_, hi, hin2, hi3⟩
  have : Split.det3 (p (i + 2) - p i) (p (i + 3) - p i) w =
      Split.det3 (p (i + 3) - p (i + 2)) (p i - p (i + 2)) w := by
    simp only [Split.det3, PiLp.sub_apply]; ring
  rw [this]; exact hcv

/-! ## Wall view `w0` and `EPWall` predicate -/

/-- The G-free wall view `w0 := (1 + 2 ω5 + ω4 ω5) e_b + (1 + 2 ω4 + ω4 ω5) e_c`. -/
noncomputable def w0 (x : Fin 7 → ℝ³) : ℝ³ :=
  T24.HC.capView x 0 (1 + 2 * omega5 x + omega4 x * omega5 x) (1 + 2 * omega4 x + omega4 x * omega5 x)

/-- Rim cycle `0.4.6.2.5` or its reverse `0.5.2.6.4`. -/
def epLab (rev : Bool) : ZMod 5 → Fin 7 :=
  if rev then ![0, 5, 2, 6, 4] else ![0, 4, 6, 2, 5]

/-- The 3D row vector `r(i, j) = (A_i, A_i Z_j, edgePlaneSpin ...)` for the Edge-Plane Lemma. -/
noncomputable def epRowVec (x : Fin 7 → ℝ³) (w : ℝ³) (lab : ZMod 5 → Fin 7) (a i j : ZMod 5) : ℝ³ :=
  let X : ZMod 5 → ℝ³ := fun k => x (lab k)
  let d := X (a + 1) - X a
  let A := Split.det3 (X (i + 1) - X i) d w
  let Z := ⟪X j - X a, w⟫
  let S := edgePlaneSpin X w a i j
  !₂[A, A * Z, S]

/-! ## Persistence to `w_eps` and main theorems -/

private theorem eventually_pos_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : 0 < f 0) :
    ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), 0 < f eps :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0)

private theorem eventually_ne_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
    ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), f eps ≠ 0 :=
  (eventually_pos_of_continuousAt hf.abs (abs_pos.2 h0)).mono fun _ h => abs_pos.1 h

private theorem continuous_det3_right (a b : ℝ³) : Continuous (fun w : ℝ³ => Split.det3 a b w) := by
  simp only [Split.det3]
  fun_prop

private theorem continuous_w_eps (x : Fin 7 → ℝ³) :
    Continuous (fun eps : ℝ => eps • (x 0 - x 1) + w0 x) := by
  fun_prop

private theorem continuousAt_edgePlaneSpin {x : Fin 7 → ℝ³} {lab : ZMod 5 → Fin 7} {a i j : ZMod 5}
    {w₀ : ℝ³} (hD : ⟪x (lab (a + 1)) - x (lab a), w₀⟫ ≠ 0) :
    ContinuousAt (fun w : ℝ³ => edgePlaneSpin (fun k => x (lab k)) w a i j) w₀ := by
  unfold edgePlaneSpin
  have hc1 : Continuous (fun w : ℝ³ => Split.det3 (x (lab (i + 1)) - x (lab i))
      (cross w (x (lab j) - x (lab a))) w) := by
    simp only [Split.det3, cross_0, cross_1, cross_2]; fun_prop
  have hc2 : Continuous (fun w : ℝ³ => Split.det3 (x (lab (i + 1)) - x (lab i))
      (cross (x (lab (a + 1)) - x (lab a)) w) w) := by
    simp only [Split.det3, cross_0, cross_1, cross_2]; fun_prop
  exact hc1.continuousAt.add (((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.div
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt hD).mul hc2.continuousAt)

private theorem continuousAt_epRowVec {x : Fin 7 → ℝ³} {lab : ZMod 5 → Fin 7} {a i j : ZMod 5}
    {w₀ : ℝ³} (hD : ⟪x (lab (a + 1)) - x (lab a), w₀⟫ ≠ 0) :
    ContinuousAt (fun w : ℝ³ => epRowVec x w lab a i j) w₀ := by
  unfold epRowVec
  have hA := (continuous_det3_right (x (lab (i + 1)) - x (lab i))
    (x (lab (a + 1)) - x (lab a))).continuousAt (x := w₀)
  have hZ : ContinuousAt (fun w : ℝ³ => ⟪x (lab j) - x (lab a), w⟫) w₀ := by fun_prop
  have hS := continuousAt_edgePlaneSpin (x := x) (lab := lab) (a := a) (i := i) (j := j) hD
  have hvec : Continuous (fun p : ℝ × ℝ × ℝ => !₂[p.1, p.2.1, p.2.2]) := by
    change Continuous (fun p : ℝ × ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2.1, p.2.2])
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro k
    fin_cases k <;> simp <;> fun_prop
  exact hvec.continuousAt.comp (hA.prodMk ((hA.mul hZ).prodMk hS))

private theorem inner_epRow_cross_left (r₁ r₂ : ℝ³) (σ : ℝ) :
    (σ • cross r₁ r₂) 0 * r₁ 0 + (σ • cross r₁ r₂) 1 * r₁ 1 + (σ • cross r₁ r₂) 2 * r₁ 2 = 0 := by
  simp only [PiLp.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]; ring

private theorem inner_epRow_cross_right (r₁ r₂ : ℝ³) (σ : ℝ) :
    (σ • cross r₁ r₂) 0 * r₂ 0 + (σ • cross r₁ r₂) 1 * r₂ 1 + (σ • cross r₁ r₂) 2 * r₂ 2 = 0 := by
  simp only [PiLp.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]; ring

private lemma ep_h2_or_6 (rev : Bool) (i : ZMod 5) (hia : i ≠ 2) :
    (2 ≠ epLab rev i ∧ 2 ≠ epLab rev (i + 1)) ∨ (6 ≠ epLab rev i ∧ 6 ≠ epLab rev (i + 1)) := by
  revert i hia
  cases rev <;> decide

end Minimality.T24.EU
