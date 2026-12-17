module

public import Minimality.GenericFree
public import Minimality.Type24EPHide
public import Minimality.Type24W2OC

@[expose] public section

/-!
# Parallel-edge spin certificate (Astra A10 section 2) as a `Gen.FreeAny` lemma

A strict hexagonal rim `lab 0 .. lab 5` at a view `w` whose edge `lab 3 → lab 4` projects parallel to the
edge `lab 0 → lab 1` (`x (lab 4) - x (lab 3) = β • e + γ • w`, `γ ≠ 0`, `e = x (lab 1) - x (lab 0)`), with a
depth threshold `T` separating `{lab 0, lab 4, lab 5}` (below) from `{lab 1, lab 2, lab 3}` (above), is
first-order free at a tilted view `w + ε • (d • u)` (`u = x (lab 5) - x (lab 0)`), with the spin motion
`ω = e × w_ε + ε l e`, velocity `ω × (y - o) + T e + ε² u`.  Rows of edge `01` are of order `ε²`, rows
of edge `34` of order `ε` (solved for `(d, l)` by Cramer), all others of order `1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.PEFree

open Minimality Minimality.Split

/-! ## Eventual positivity of a cubic with lexicographically positive coefficients -/

theorem ev_pos_cubic {c0 c1 c2 c3 : ℝ}
    (h : 0 < c0 ∨ (c0 = 0 ∧ 0 < c1) ∨ (c0 = 0 ∧ c1 = 0 ∧ 0 < c2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  rcases h with h | ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · have hc : Continuous fun ε : ℝ => c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 := by fun_prop
    have h' : (0 : ℝ) < c0 + c1 * 0 + c2 * 0 ^ 2 + c3 * 0 ^ 3 := by simpa using h
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds h'))
  · have hc : Continuous fun ε : ℝ => c1 + c2 * ε + c3 * ε ^ 2 := by fun_prop
    have h' : (0 : ℝ) < c1 + c2 * 0 + c3 * 0 ^ 2 := by simpa using h
    have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c1 + c2 * ε + c3 * ε ^ 2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds h'))
    filter_upwards [hg, hpos] with ε hg hε
    have e : c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 = ε * (c1 + c2 * ε + c3 * ε ^ 2) := by
      rw [h0]; ring
    rw [e]; exact mul_pos hε hg
  · have hc : Continuous fun ε : ℝ => c2 + c3 * ε := by fun_prop
    have h' : (0 : ℝ) < c2 + c3 * 0 := by simpa using h
    have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c2 + c3 * ε :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds h'))
    filter_upwards [hg, hpos] with ε hg hε
    have e : c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 = ε ^ 2 * (c2 + c3 * ε) := by
      rw [h0, h1]; ring
    rw [e]; exact mul_pos (pow_pos hε 2) hg

/-! ## Rows as polynomials in `ε` -/

/-- A row `Split.det3 A (V0 + ε V1 + ε² V2) (w + ε w1)` is lexicographically positive in `ε`. -/
def LexPos (A V0 V1 V2 w w1 : ℝ³) : Prop :=
  0 < Split.det3 A V0 w ∨ (Split.det3 A V0 w = 0 ∧ 0 < Split.det3 A V1 w + Split.det3 A V0 w1) ∨
    (Split.det3 A V0 w = 0 ∧ Split.det3 A V1 w + Split.det3 A V0 w1 = 0 ∧ 0 < Split.det3 A V2 w + Split.det3 A V1 w1)

theorem det3_expand2 (A V0 V1 V2 w w1 : ℝ³) (ε : ℝ) :
    Split.det3 A (V0 + ε • V1 + ε ^ 2 • V2) (w + ε • w1) =
      Split.det3 A V0 w + (Split.det3 A V1 w + Split.det3 A V0 w1) * ε + (Split.det3 A V2 w + Split.det3 A V1 w1) * ε ^ 2 +
        Split.det3 A V2 w1 * ε ^ 3 := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem vel_expand (ω0 ω1 τ0 τ1 τ2 X : ℝ³) (ε : ℝ) :
    cross (ω0 + ε • ω1) X + (τ0 + ε • τ1 + ε ^ 2 • τ2) =
      (cross ω0 X + τ0) + ε • (cross ω1 X + τ1) + ε ^ 2 • τ2 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem ev_row {A X ω0 ω1 τ0 τ1 τ2 w w1 : ℝ³}
    (h : LexPos A (cross ω0 X + τ0) (cross ω1 X + τ1) τ2 w w1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < Split.det3 A (cross (ω0 + ε • ω1) X + (τ0 + ε • τ1 + ε ^ 2 • τ2)) (w + ε • w1) := by
  filter_upwards [ev_pos_cubic (c3 := Split.det3 A τ2 w1) h] with ε hε
  rw [vel_expand, det3_expand2]; exact hε

theorem ev_det {A B w w1 : ℝ³} (h : 0 < Split.det3 A B w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Split.det3 A B (w + ε • w1) := by
  filter_upwards [ev_pos_cubic (c1 := Split.det3 A B w1) (c2 := 0) (c3 := 0) (Or.inl h)] with ε hε
  have e : Split.det3 A B (w + ε • w1) = Split.det3 A B w + Split.det3 A B w1 * ε + 0 * ε ^ 2 + 0 * ε ^ 3 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; exact hε

/-- A rim corner `P → X → Q` with both rows lexicographically positive stays a `Split.TiltCert` corner. -/
theorem ev_tilt_rim {n : ℕ} {x : Fin n → ℝ³} {P X Q : Fin n} {ω0 ω1 τ0 τ1 τ2 w w1 : ℝ³}
    (hc : 0 < Split.det3 (x Q - x X) (x P - x X) w)
    (h1 : LexPos (x Q - x X) (cross ω0 (x X) + τ0) (cross ω1 (x X) + τ1) τ2 w w1)
    (h2 : LexPos (x X - x P) (cross ω0 (x X) + τ0) (cross ω1 (x X) + τ1) τ2 w w1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert (univ.image x) (w + ε • w1) (ω0 + ε • ω1)
      (τ0 + ε • τ1 + ε ^ 2 • τ2) (x X) := by
  filter_upwards [ev_det (w1 := w1) hc, ev_row h1, ev_row h2] with ε a b c
  exact Or.inl ⟨x P, mem_image_of_mem _ (mem_univ _), x Q, mem_image_of_mem _ (mem_univ _), a, b, c⟩

/-- A point strictly inside a projected triangle stays inside under a small tilt. -/
theorem ev_tilt_tri {V : Finset ℝ³} {y w w1 : ℝ³} (ω τ : ℝ → ℝ³)
    (h : ∃ p ∈ V, ∃ q ∈ V, ∃ r ∈ V, 0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (y - p) w ∧
      0 < Split.det3 (r - q) (y - q) w ∧ 0 < Split.det3 (p - r) (y - r) w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert V (w + ε • w1) (ω ε) (τ ε) y := by
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ := h
  filter_upwards [ev_det (w1 := w1) h1, ev_det (w1 := w1) h2, ev_det (w1 := w1) h3,
    ev_det (w1 := w1) h4] with ε a b c d
  exact Or.inr ⟨p, hp, q, hq, r, hr, a, b, c, d⟩

/-! ## The spin motion (scaled by `σ ≠ 0`): row identities -/

/-- Order-0 coefficient of every row: `σ (T - depth) det3 A e w`. -/
theorem row0 (A X o e w : ℝ³) (σ T : ℝ) :
    Split.det3 A (cross (σ • cross e w) X + σ • (T • e - cross (cross e w) o)) w =
      σ * (T - ⟪X - o, w⟫) * Split.det3 A e w := by
  simp only [Split.det3, inner3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- A row with positive order-0 coefficient. -/
theorem lex_c0 {A X o e w : ℝ³} {σ T : ℝ} (ω1 τ1 τ2 w1 : ℝ³)
    (h : 0 < σ * (T - ⟪X - o, w⟫) * Split.det3 A e w) :
    LexPos A (cross (σ • cross e w) X + σ • (T • e - cross (cross e w) o)) (cross ω1 X + τ1) τ2 w w1 :=
  Or.inl (by rw [row0]; exact h)

/-- The rows of the base edge `e` (at points `o + s e`) are of order `ε²` with coefficient `det3 e u w`. -/
theorem lex_base (o e u w : ℝ³) (σ T d l s : ℝ) (hD : 0 < Split.det3 e u w) :
    LexPos e (cross (σ • cross e w) (o + s • e) + σ • (T • e - cross (cross e w) o))
      (cross ((σ * d) • cross e u + l • e) (o + s • e) + -cross ((σ * d) • cross e u + l • e) o)
      u w (d • u) := by
  refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
  · simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  · have e1 : Split.det3 e u w + Split.det3 e (cross ((σ * d) • cross e u + l • e) (o + s • e) +
        -cross ((σ * d) • cross e u + l • e) o) (d • u) = Split.det3 e u w := by
      simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1]; exact hD

/-- The rows of the parallel edge `β e + γ w` are of order `ε`; the coefficient is (8) of Astra A10. -/
theorem lex_par (o e u w X : ℝ³) (σ T d l β γ : ℝ)
    (h : σ * d * γ * (T - ⟪X - o, w⟫) * Split.det3 w e u +
      l * β * Split.det3 e (cross e (X - o)) w = 1) :
    LexPos (β • e + γ • w) (cross (σ • cross e w) X + σ • (T • e - cross (cross e w) o))
      (cross ((σ * d) • cross e u + l • e) X + -cross ((σ * d) • cross e u + l • e) o) u w (d • u) := by
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  · have e1 : Split.det3 (β • e + γ • w) (cross ((σ * d) • cross e u + l • e) X +
          -cross ((σ * d) • cross e u + l • e) o) w +
        Split.det3 (β • e + γ • w) (cross (σ • cross e w) X + σ • (T • e - cross (cross e w) o)) (d • u) =
        σ * d * γ * (T - ⟪X - o, w⟫) * Split.det3 w e u + l * β * Split.det3 e (cross e (X - o)) w := by
      simp only [Split.det3, inner3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, h]; exact one_pos

/-- `J₄ - J₃ = γ · det3 e (e × w) w` along a parallel edge. -/
theorem J_diff (e w Y : ℝ³) (β γ : ℝ) :
    Split.det3 e (cross e (Y + (β • e + γ • w))) w - Split.det3 e (cross e Y) w =
      γ * Split.det3 e (cross e w) w := by
  simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `det3 e (e × w) w ≠ 0` once `e, w` span a plane (some `det3 e u w ≠ 0`). -/
theorem J_ne (e u w : ℝ³) (h : Split.det3 e u w ≠ 0) : Split.det3 e (cross e w) w ≠ 0 := by
  have hJ : Split.det3 e (cross e w) w =
      -((cross e w 0) ^ 2 + (cross e w 1) ^ 2 + (cross e w 2) ^ 2) := by
    simp only [Split.det3, cross_0, cross_1, cross_2]; ring
  have hD : Split.det3 e u w = -(u 0 * cross e w 0 + u 1 * cross e w 1 + u 2 * cross e w 2) := by
    simp only [Split.det3, cross_0, cross_1, cross_2]; ring
  intro h0
  rw [hJ] at h0
  have a0 : cross e w 0 = 0 := by
    nlinarith [sq_nonneg (cross e w 0), sq_nonneg (cross e w 1), sq_nonneg (cross e w 2)]
  have a1 : cross e w 1 = 0 := by
    nlinarith [sq_nonneg (cross e w 0), sq_nonneg (cross e w 1), sq_nonneg (cross e w 2)]
  have a2 : cross e w 2 = 0 := by
    nlinarith [sq_nonneg (cross e w 0), sq_nonneg (cross e w 1), sq_nonneg (cross e w 2)]
  apply h; rw [hD, a0, a1, a2]; ring

theorem det3_par (e w B : ℝ³) (β γ : ℝ) : Split.det3 (β • e + γ • w) B w = β * Split.det3 e B w := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_ne_zero_of_pos {A B w : ℝ³} (h : 0 < Split.det3 A B w) : w ≠ 0 := by
  rintro rfl; simp [Split.det3] at h

/-! ## The parallel-edge lemma -/

/-- Core form: with the threshold `T` off the single bad value (`K ≠ 0`). -/
theorem parallelEdge_freeAny_core {n : ℕ} (x : Fin n → ℝ³) (lab : ZMod 6 → Fin n) (w : ℝ³)
    (β γ σ T : ℝ)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (hpar : x (lab 4) - x (lab 3) = β • (x (lab 1) - x (lab 0)) + γ • w) (hγ : γ ≠ 0)
    (hT0 : 0 < σ * T) (hT4 : 0 < σ * (T - ⟪x (lab 4) - x (lab 0), w⟫))
    (hT5 : 0 < σ * (T - ⟪x (lab 5) - x (lab 0), w⟫))
    (hT1 : 0 < σ * (⟪x (lab 1) - x (lab 0), w⟫ - T)) (hT2 : 0 < σ * (⟪x (lab 2) - x (lab 0), w⟫ - T))
    (hT3 : 0 < σ * (⟪x (lab 3) - x (lab 0), w⟫ - T))
    (hK : (T - ⟪x (lab 3) - x (lab 0), w⟫) *
        Split.det3 (x (lab 1) - x (lab 0)) (cross (x (lab 1) - x (lab 0)) (x (lab 4) - x (lab 0))) w -
      (T - ⟪x (lab 4) - x (lab 0), w⟫) *
        Split.det3 (x (lab 1) - x (lab 0)) (cross (x (lab 1) - x (lab 0)) (x (lab 3) - x (lab 0))) w ≠ 0) :
    Gen.FreeAny x := by
  have hσ : σ ≠ 0 := by rintro rfl; simp at hT0
  -- rim facts
  have rim : ∀ i j m : ZMod 6, j = i + 1 → m ≠ i → m ≠ j →
      0 < Split.det3 (x (lab j) - x (lab i)) (x (lab m) - x (lab i)) w := by
    intro i j m hj h0 h1; subst hj; exact hrim _ _ (hinj.ne h0) (hinj.ne h1)
  have r01_2 := rim 0 1 2 (by decide) (by decide) (by decide)
  have r01_3 := rim 0 1 3 (by decide) (by decide) (by decide)
  have r01_5 := rim 0 1 5 (by decide) (by decide) (by decide)
  have r34_0 := rim 3 4 0 (by decide) (by decide) (by decide)
  have r34_2 := rim 3 4 2 (by decide) (by decide) (by decide)
  have r34_5 := rim 3 4 5 (by decide) (by decide) (by decide)
  rw [hpar, det3_par] at r34_0 r34_2 r34_5
  -- β < 0
  have hβ : β < 0 := by
    have e1 : Split.det3 (x (lab 1) - x (lab 0)) (x (lab 0) - x (lab 3)) w =
        -Split.det3 (x (lab 1) - x (lab 0)) (x (lab 3) - x (lab 0)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e1] at r34_0; nlinarith
  -- the order-0 signs
  have s1 : Split.det3 (x (lab 2) - x (lab 1)) (x (lab 1) - x (lab 0)) w < 0 := by
    have e1 : Split.det3 (x (lab 2) - x (lab 1)) (x (lab 1) - x (lab 0)) w =
        -Split.det3 (x (lab 1) - x (lab 0)) (x (lab 2) - x (lab 0)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e1]; linarith
  have s2 : Split.det3 (x (lab 3) - x (lab 2)) (x (lab 1) - x (lab 0)) w < 0 := by
    have e1 : Split.det3 (x (lab 3) - x (lab 2)) (x (lab 1) - x (lab 0)) w =
        Split.det3 (x (lab 1) - x (lab 0)) (x (lab 2) - x (lab 3)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e1]; nlinarith
  have s4 : 0 < Split.det3 (x (lab 5) - x (lab 4)) (x (lab 1) - x (lab 0)) w := by
    have e0 : Split.det3 (x (lab 1) - x (lab 0)) (x (lab 4) - x (lab 3)) w = 0 := by
      rw [hpar]; simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e1 : Split.det3 (x (lab 5) - x (lab 4)) (x (lab 1) - x (lab 0)) w =
        Split.det3 (x (lab 1) - x (lab 0)) (x (lab 4) - x (lab 3)) w -
          Split.det3 (x (lab 1) - x (lab 0)) (x (lab 5) - x (lab 3)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e1, e0]; nlinarith
  have s5 : 0 < Split.det3 (x (lab 0) - x (lab 5)) (x (lab 1) - x (lab 0)) w := by
    have e1 : Split.det3 (x (lab 0) - x (lab 5)) (x (lab 1) - x (lab 0)) w =
        Split.det3 (x (lab 1) - x (lab 0)) (x (lab 5) - x (lab 0)) w := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e1]; exact r01_5
  -- Cramer for (d, l)
  set o := x (lab 0) with ho
  set e := x (lab 1) - x (lab 0) with he
  set u := x (lab 5) - x (lab 0) with hu
  have hDu : 0 < Split.det3 w e u := by
    have e1 : Split.det3 w e u = Split.det3 e u w := by simp only [Split.det3]; ring
    rw [e1]; exact r01_5
  set a3 := σ * γ * (T - ⟪x (lab 3) - o, w⟫) * Split.det3 w e u with ha3
  set a4 := σ * γ * (T - ⟪x (lab 4) - o, w⟫) * Split.det3 w e u with ha4
  set b3 := β * Split.det3 e (cross e (x (lab 3) - o)) w with hb3
  set b4 := β * Split.det3 e (cross e (x (lab 4) - o)) w with hb4
  have hΔ : a3 * b4 - a4 * b3 ≠ 0 := by
    have e1 : a3 * b4 - a4 * b3 = σ * β * γ * Split.det3 w e u *
        ((T - ⟪x (lab 3) - o, w⟫) * Split.det3 e (cross e (x (lab 4) - o)) w -
          (T - ⟪x (lab 4) - o, w⟫) * Split.det3 e (cross e (x (lab 3) - o)) w) := by
      rw [ha3, ha4, hb3, hb4]; ring
    rw [e1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ hβ.ne) hγ) hDu.ne') hK
  set d := (b4 - b3) / (a3 * b4 - a4 * b3) with hd
  set l := (a3 - a4) / (a3 * b4 - a4 * b3) with hl
  have hc3 : σ * d * γ * (T - ⟪x (lab 3) - o, w⟫) * Split.det3 w e u +
      l * β * Split.det3 e (cross e (x (lab 3) - o)) w = 1 := by
    have : d * a3 + l * b3 = 1 := by
      have e2 : d * a3 + l * b3 = ((b4 - b3) * a3 + (a3 - a4) * b3) / (a3 * b4 - a4 * b3) := by
        rw [hd, hl]; ring
      rw [e2, div_eq_one_iff_eq hΔ]; ring
    rw [ha3, hb3] at this; linear_combination this
  have hc4 : σ * d * γ * (T - ⟪x (lab 4) - o, w⟫) * Split.det3 w e u +
      l * β * Split.det3 e (cross e (x (lab 4) - o)) w = 1 := by
    have : d * a4 + l * b4 = 1 := by
      have e2 : d * a4 + l * b4 = ((b4 - b3) * a4 + (a3 - a4) * b4) / (a3 * b4 - a4 * b3) := by
        rw [hd, hl]; ring
      rw [e2, div_eq_one_iff_eq hΔ]; ring
    rw [ha4, hb4] at this; linear_combination this
  -- the motion
  set ω0 := σ • cross e w with hω0
  set ω1 := (σ * d) • cross e u + l • e with hω1
  set τ0 := σ • (T • e - cross (cross e w) o) with hτ0
  set τ1 := -cross ω1 o with hτ1
  -- the twelve rows
  have L01a : LexPos e (cross ω0 o + τ0) (cross ω1 o + τ1) u w (d • u) := by
    have := lex_base o e u w σ T d l 0 r01_5
    have hx : o + (0 : ℝ) • e = o := by rw [zero_smul, add_zero]
    rw [hx] at this; exact this
  have L01b : LexPos e (cross ω0 (x (lab 1)) + τ0) (cross ω1 (x (lab 1)) + τ1) u w (d • u) := by
    have := lex_base o e u w σ T d l 1 r01_5
    have hx : o + (1 : ℝ) • e = x (lab 1) := by rw [one_smul, he, ho]; abel
    rw [hx] at this; exact this
  have L34a : LexPos (x (lab 4) - x (lab 3)) (cross ω0 (x (lab 3)) + τ0) (cross ω1 (x (lab 3)) + τ1)
      u w (d • u) := by
    rw [hpar]; exact lex_par o e u w (x (lab 3)) σ T d l β γ hc3
  have L34b : LexPos (x (lab 4) - x (lab 3)) (cross ω0 (x (lab 4)) + τ0) (cross ω1 (x (lab 4)) + τ1)
      u w (d • u) := by
    rw [hpar]; exact lex_par o e u w (x (lab 4)) σ T d l β γ hc4
  have hz0 : ⟪x (lab 0) - o, w⟫ = 0 := by simp [ho]
  have L12a := lex_c0 (X := x (lab 1)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (by have h := mul_pos hT1 (neg_pos.2 s1); convert h using 1; ring)
  have L12b := lex_c0 (X := x (lab 2)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (by have h := mul_pos hT2 (neg_pos.2 s1); convert h using 1; ring)
  have L23a := lex_c0 (X := x (lab 2)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (by have h := mul_pos hT2 (neg_pos.2 s2); convert h using 1; ring)
  have L23b := lex_c0 (X := x (lab 3)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (by have h := mul_pos hT3 (neg_pos.2 s2); convert h using 1; ring)
  have L45a := lex_c0 (X := x (lab 4)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (mul_pos hT4 s4)
  have L45b := lex_c0 (X := x (lab 5)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (mul_pos hT5 s4)
  have L50a := lex_c0 (X := x (lab 5)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (mul_pos hT5 s5)
  have L50b := lex_c0 (X := x (lab 0)) (o := o) (e := e) (w := w) (σ := σ) (T := T) ω1 τ1 u (d • u)
    (by rw [hz0, sub_zero]; exact mul_pos hT0 s5)
  -- corners
  have C0 := rim 0 1 5 (by decide) (by decide) (by decide)
  have C1 := rim 1 2 0 (by decide) (by decide) (by decide)
  have C2 := rim 2 3 1 (by decide) (by decide) (by decide)
  have C3 := rim 3 4 2 (by decide) (by decide) (by decide)
  have C4 := rim 4 5 3 (by decide) (by decide) (by decide)
  have C5 := rim 5 0 4 (by decide) (by decide) (by decide)
  -- eventually every point has a certificate
  have hall : ∀ m : Fin n, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert (univ.image x) (w + ε • (d • u))
      (ω0 + ε • ω1) (τ0 + ε • τ1 + ε ^ 2 • u) (x m) := by
    intro m
    by_cases hm : ∃ i, m = lab i
    · obtain ⟨i, rfl⟩ := hm
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ev_tilt_rim (P := lab 5) (Q := lab 1) C0 L01a L50b
      · exact ev_tilt_rim (P := lab 0) (Q := lab 2) C1 L12a L01b
      · exact ev_tilt_rim (P := lab 1) (Q := lab 3) C2 L23a L12b
      · exact ev_tilt_rim (P := lab 2) (Q := lab 4) C3 L34a L23b
      · exact ev_tilt_rim (P := lab 3) (Q := lab 5) C4 L45a L34b
      · exact ev_tilt_rim (P := lab 4) (Q := lab 0) C5 L50a L45b
    · push Not at hm
      exact ev_tilt_tri (fun ε => ω0 + ε • ω1) (fun ε => τ0 + ε • τ1 + ε ^ 2 • u) (hhid m hm)
  have hev := (Filter.eventually_all.2 hall).and (ev_det (w1 := d • u) C0)
  obtain ⟨ε, hε, hC⟩ := hev.exists
  refine ⟨w + ε • (d • u), det3_ne_zero_of_pos hC, ω0 + ε • ω1, τ0 + ε • τ1 + ε ^ 2 • u, ?_⟩
  intro y hy
  obtain ⟨m, -, rfl⟩ := mem_image.1 hy
  exact hε m

/-- **Parallel-edge lemma (Astra A10 section 2), frame-free.**  A strict hexagonal rim `lab 0 .. lab 5` at the
view `w` (every other point hidden in a projected triangle) whose edge `lab 3 → lab 4` projects parallel to the
base edge `lab 0 → lab 1` but is not parallel to it in space (`γ ≠ 0`), and a depth threshold `T` (relative to
`x (lab 0)`, on the side `σ`) with `{lab 0, lab 4, lab 5}` strictly on one side and `{lab 1, lab 2, lab 3}` strictly
on the other, give a first-order free view near `w`. -/
theorem parallelEdge_freeAny {n : ℕ} (x : Fin n → ℝ³) (lab : ZMod 6 → Fin n) (w : ℝ³) (β γ σ T : ℝ)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (hpar : x (lab 4) - x (lab 3) = β • (x (lab 1) - x (lab 0)) + γ • w) (hγ : γ ≠ 0)
    (hT0 : 0 < σ * T) (hT4 : 0 < σ * (T - ⟪x (lab 4) - x (lab 0), w⟫))
    (hT5 : 0 < σ * (T - ⟪x (lab 5) - x (lab 0), w⟫))
    (hT1 : 0 < σ * (⟪x (lab 1) - x (lab 0), w⟫ - T)) (hT2 : 0 < σ * (⟪x (lab 2) - x (lab 0), w⟫ - T))
    (hT3 : 0 < σ * (⟪x (lab 3) - x (lab 0), w⟫ - T)) :
    Gen.FreeAny x := by
  have hσ : σ ≠ 0 := by rintro rfl; simp at hT0
  set z3 := ⟪x (lab 3) - x (lab 0), w⟫
  set z4 := ⟪x (lab 4) - x (lab 0), w⟫
  set J3 := Split.det3 (x (lab 1) - x (lab 0)) (cross (x (lab 1) - x (lab 0)) (x (lab 3) - x (lab 0))) w
    with hJ3
  set J4 := Split.det3 (x (lab 1) - x (lab 0)) (cross (x (lab 1) - x (lab 0)) (x (lab 4) - x (lab 0))) w
    with hJ4
  by_cases hK : (T - z3) * J4 - (T - z4) * J3 ≠ 0
  · exact parallelEdge_freeAny_core x lab w β γ σ T hinj hrim hhid hpar hγ hT0 hT4 hT5 hT1 hT2 hT3 hK
  push Not at hK
  have hD : 0 < Split.det3 (x (lab 1) - x (lab 0)) (x (lab 5) - x (lab 0)) w := by
    have := hrim (lab 5) 0 (hinj.ne (by decide)) (hinj.ne (by decide)); rwa [zero_add] at this
  have hJ : J4 - J3 ≠ 0 := by
    have e1 : x (lab 4) - x (lab 0) =
        (x (lab 3) - x (lab 0)) + (β • (x (lab 1) - x (lab 0)) + γ • w) := by rw [← hpar]; abel
    rw [hJ4, hJ3, e1, J_diff]
    exact mul_ne_zero hγ (J_ne _ _ _ hD.ne')
  set m := min (min (σ * (⟪x (lab 1) - x (lab 0), w⟫ - T)) (σ * (⟪x (lab 2) - x (lab 0), w⟫ - T)))
    (σ * (z3 - T)) with hm
  have hm0 : 0 < m := lt_min (lt_min hT1 hT2) hT3
  have hm1 : m ≤ σ * (⟪x (lab 1) - x (lab 0), w⟫ - T) := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ σ * (⟪x (lab 2) - x (lab 0), w⟫ - T) := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ σ * (z3 - T) := min_le_right _ _
  set t := m / (2 * σ) with ht
  have hst : σ * t = m / 2 := by rw [ht]; field_simp
  have ht0 : t ≠ 0 := div_ne_zero hm0.ne' (mul_ne_zero two_ne_zero hσ)
  refine parallelEdge_freeAny_core x lab w β γ σ (T + t) hinj hrim hhid hpar hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · have e1 : (T + t - z3) * J4 - (T + t - z4) * J3 = ((T - z3) * J4 - (T - z4) * J3) + t * (J4 - J3) := by
      ring
    rw [e1, hK, zero_add]; exact mul_ne_zero ht0 hJ

/-- Depth hypothesis in the `max < min` form of Astra A10 (6) (orientation `σ = 1`). -/
theorem parallelEdge_freeAny_maxmin {n : ℕ} (x : Fin n → ℝ³) (lab : ZMod 6 → Fin n) (w : ℝ³) (β γ : ℝ)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (hpar : x (lab 4) - x (lab 3) = β • (x (lab 1) - x (lab 0)) + γ • w) (hγ : γ ≠ 0)
    (hdepth : max (max 0 ⟪x (lab 4) - x (lab 0), w⟫) ⟪x (lab 5) - x (lab 0), w⟫ <
      min (min ⟪x (lab 1) - x (lab 0), w⟫ ⟪x (lab 2) - x (lab 0), w⟫) ⟪x (lab 3) - x (lab 0), w⟫) :
    Gen.FreeAny x := by
  set lo := max (max 0 ⟪x (lab 4) - x (lab 0), w⟫) ⟪x (lab 5) - x (lab 0), w⟫ with hlo
  set hi := min (min ⟪x (lab 1) - x (lab 0), w⟫ ⟪x (lab 2) - x (lab 0), w⟫) ⟪x (lab 3) - x (lab 0), w⟫
    with hhi
  have l0 : 0 ≤ lo := (le_max_left _ _).trans (le_max_left _ _)
  have l4 : ⟪x (lab 4) - x (lab 0), w⟫ ≤ lo := (le_max_right _ _).trans (le_max_left _ _)
  have l5 : ⟪x (lab 5) - x (lab 0), w⟫ ≤ lo := le_max_right _ _
  have h1 : hi ≤ ⟪x (lab 1) - x (lab 0), w⟫ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : hi ≤ ⟪x (lab 2) - x (lab 0), w⟫ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : hi ≤ ⟪x (lab 3) - x (lab 0), w⟫ := min_le_right _ _
  refine parallelEdge_freeAny x lab w β γ 1 ((lo + hi) / 2) hinj hrim hhid hpar hγ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    linarith

theorem strictRimN_shift {n : ℕ} {x : Fin n → ℝ³} {w : ℝ³} {lab : ZMod 6 → Fin n} (s : ZMod 6)
    (h : StrictRimN x w lab) : StrictRimN x w (fun i => lab (i + s)) := by
  intro m i h0 h1
  have e : i + 1 + s = i + s + 1 := by ring
  have h1' : m ≠ lab (i + s + 1) := by rw [← e]; exact h1
  have := h m (i + s) h0 h1'
  rw [← e] at this
  exact this

/-! ## Type 24: the rim `1-2-5-3-4-6` from the facet signs (front `126 235 236 346`) -/

section Type24

open Minimality.H21 Minimality.T24.SAT

/-- **`parallelEdge_freeAny24`** (spec `pefree`): a type-24 polytope, a view `w` with the facet signs of the
pattern `SF.patB` (front `126, 235, 236, 346`; back `012, 016, 025, 0345, 046`), the projected edge `34`
parallel to `12` (`x 4 - x 3 = β (x 2 - x 1) + γ w`, `γ ≠ 0`), the depths (6) `max(0, z6, z4) < min(z2, z5, z3)`
(`z_l = ⟪x l - x 1, w⟫`) and `x 0` strictly inside a projected triangle, give `Gen.FreeAny x`.  Both orientations
of the rim are covered (`σ = ±1`). -/
theorem parallelEdge_freeAny24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (β γ T : ℝ)
    (hfac : ∀ t, (T24.SF.patB t = true → 0 < ⟪F.N t, w⟫) ∧ (T24.SF.patB t = false → ⟪F.N t, w⟫ < 0))
    (hpar : x 4 - x 3 = β • (x 2 - x 1) + γ • w) (hγ : γ ≠ 0)
    (h0 : 0 < T) (h4 : ⟪x 4 - x 1, w⟫ < T) (h6 : ⟪x 6 - x 1, w⟫ < T)
    (h2 : T < ⟪x 2 - x 1, w⟫) (h5 : T < ⟪x 5 - x 1, w⟫) (h3 : T < ⟪x 3 - x 1, w⟫)
    (hhid : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) w ∧ 0 < Split.det3 (q - p) (x 0 - p) w ∧
      0 < Split.det3 (r - q) (x 0 - q) w ∧ 0 < Split.det3 (p - r) (x 0 - r) w) :
    Gen.FreeAny x := by
  obtain ⟨ρ, hρ, hrimρ⟩ := T24.EH.rim_det_all F (k := 6) (by norm_num) T24.SF.cB T24.SF.cB_inj
    T24.SF.patB T24.SF.cB_cyc w hfac
  simp only [inner_sub_left] at h4 h6 h2 h5 h3 h0 ⊢
  rcases hρ with rfl | rfl
  · -- counterclockwise: `lab = cB = (1, 2, 5, 3, 4, 6)`, `σ = 1`
    have hor : 0 < Split.det3 (x (T24.SF.cB 1) - x (T24.SF.cB 0)) (x (T24.SF.cB 2) - x (T24.SF.cB 0)) w := by
      have := hrimρ 0 (T24.SF.cB 2) (by decide) (by decide)
      rw [one_mul, zero_add] at this; exact this
    obtain ⟨hinj, hsr⟩ := T24.EH.strictRimN_of_facets F (k := 6) (by norm_num) T24.SF.cB T24.SF.cB_inj
      T24.SF.patB T24.SF.cB_cyc w hfac T24.SF.cB (Or.inl rfl) hor
    have c0 : T24.SF.cB 0 = 1 := by decide
    have c1 : T24.SF.cB 1 = 2 := by decide
    have c2 : T24.SF.cB 2 = 5 := by decide
    have c3 : T24.SF.cB 3 = 3 := by decide
    have c4 : T24.SF.cB 4 = 4 := by decide
    have c5 : T24.SF.cB 5 = 6 := by decide
    have hhid' : HiddenInTriangles x w T24.SF.cB := by
      intro m hm
      have : m = 0 := by revert m hm; decide
      subst this; exact hhid
    refine parallelEdge_freeAny x T24.SF.cB w β γ 1 T hinj hsr hhid' ?_ hγ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [c0, c1, c2, c3, c4, c5, inner_sub_left, one_mul]
    · exact hpar
    all_goals linarith
  · -- clockwise: `lab = (2, 1, 6, 4, 3, 5)`, `σ = -1`
    have hor : 0 < Split.det3 (x ((fun i => T24.SF.cB (-i)) 1) - x ((fun i => T24.SF.cB (-i)) 0))
        (x ((fun i => T24.SF.cB (-i)) 2) - x ((fun i => T24.SF.cB (-i)) 0)) w := by
      have := hrimρ 5 4 (by decide) (by decide)
      have e1 : T24.SF.cB (5 + 1) = 1 := by decide
      have e2 : T24.SF.cB 5 = 6 := by decide
      have e3 : T24.SF.cB (-1) = 6 := by decide
      have e4 : T24.SF.cB (-0) = 1 := by decide
      have e5 : T24.SF.cB (-2) = 4 := by decide
      rw [e1, e2] at this
      show 0 < Split.det3 (x (T24.SF.cB (-1)) - x (T24.SF.cB (-0))) (x (T24.SF.cB (-2)) - x (T24.SF.cB (-0))) w
      rw [e3, e4, e5]
      have e6 : Split.det3 (x 6 - x 1) (x 4 - x 1) w = -Split.det3 (x 1 - x 6) (x 4 - x 6) w := by
        simp only [Split.det3, PiLp.sub_apply]; ring
      rw [e6]; linarith
    obtain ⟨hinj, hsr⟩ := T24.EH.strictRimN_of_facets F (k := 6) (by norm_num) T24.SF.cB T24.SF.cB_inj
      T24.SF.patB T24.SF.cB_cyc w hfac (fun i => T24.SF.cB (-i)) (Or.inr rfl) hor
    obtain ⟨lab, hlab⟩ : ∃ lab : ZMod 6 → Fin 7, lab = fun i => (fun j => T24.SF.cB (-j)) (i + 5) :=
      ⟨_, rfl⟩
    have hinj' : Function.Injective lab := by
      rw [hlab]; exact hinj.comp (add_left_injective 5)
    have hsr' : StrictRimN x w lab := by rw [hlab]; exact strictRimN_shift 5 hsr
    have c0 : lab 0 = 2 := by rw [hlab]; decide
    have c1 : lab 1 = 1 := by rw [hlab]; decide
    have c2 : lab 2 = 6 := by rw [hlab]; decide
    have c3 : lab 3 = 4 := by rw [hlab]; decide
    have c4 : lab 4 = 3 := by rw [hlab]; decide
    have c5 : lab 5 = 5 := by rw [hlab]; decide
    have hhid' : HiddenInTriangles x w lab := by
      intro m hm
      have : m = 0 := by rw [hlab] at hm; revert m; decide
      subst this; exact hhid
    refine parallelEdge_freeAny x lab w β (-γ) (-1) (T - (⟪x 2, w⟫ - ⟪x 1, w⟫)) hinj' hsr' hhid' ?_
      (neg_ne_zero.2 hγ) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [c0, c1, c2, c3, c4, c5, inner_sub_left])
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hpar]; module
    all_goals linarith

/-- **Frame form** (Astra A10 statement): frame at `x 1` (`E0 = x 0 - x 1`, `E1 = x 2 - x 1`, `E2 = x 6 - x 1`),
`x 3 = (p, q, r)`, `x 4 = (a, b, c)` in oblique coordinates, view `w = -U E0 + v E1 + E2` with `(c - r) U = p - a`,
`c ≠ r`.  (The guards `U > 0`, `H4 > max(U, H5)` of the spec are not needed: they follow from the facet signs.) -/
theorem parallelEdge_freeAny24_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (U v T : ℝ)
    (hfac : ∀ t, (T24.SF.patB t = true → 0 < ⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫) ∧
      (T24.SF.patB t = false → ⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ < 0))
    (hcr : oblX6 x 4 ≠ oblX6 x 3) (hU : (oblX6 x 4 - oblX6 x 3) * U = oblX0 x 3 - oblX0 x 4)
    (h0 : 0 < T)
    (h4 : ⟪x 4 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ < T)
    (h6 : ⟪x 6 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ < T)
    (h2 : T < ⟪x 2 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
    (h5 : T < ⟪x 5 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
    (h3 : T < ⟪x 3 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
    (hhid : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (q - p) (x 0 - p) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (r - q) (x 0 - q) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (p - r) (x 0 - r) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1))) :
    Gen.FreeAny x := by
  have r3 := T24.Cell.w2oc_rep F 3
  have r4 := T24.Cell.w2oc_rep F 4
  refine parallelEdge_freeAny24 F _ ((oblX2 x 4 - oblX2 x 3) - (oblX6 x 4 - oblX6 x 3) * v)
    (oblX6 x 4 - oblX6 x 3) T hfac ?_ (sub_ne_zero.2 hcr) h0 h4 h6 h2 h5 h3 hhid
  linear_combination (norm := module) r4 - r3 + hU • (x 0 - x 1)

end Type24

/-! ## Satisfiability of the frame-free hypotheses -/

/-- Instance data: the screen hexagon `(0,0),(1,0),(2,1),(1,2),(0,2),(-1,1)` with depths `0, 2, 2, 2, -1, -1`,
the hidden point `(1/2, 3/4, 0)`, view `w = e_z`. -/
noncomputable def xEx : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[1, 0, 2], !₂[2, 1, 2], !₂[1, 2, 2], !₂[0, 2, -1], !₂[-1, 1, -1], !₂[1/2, 3/4, 0]]
def labEx : ZMod 6 → Fin 7 := ![0, 1, 2, 3, 4, 5]
noncomputable def wEx : ℝ³ := !₂[0, 0, 1]

theorem labEx_inj : Function.Injective labEx := by decide

/-- The hypotheses of `parallelEdge_freeAny` hold at `xEx, labEx, wEx` with `β = -1`, `γ = -1`, `σ = 1`,
`T = 1`. -/
theorem parallelEdge_hyps_sat :
    Function.Injective labEx ∧ StrictRimN xEx wEx labEx ∧ HiddenInTriangles xEx wEx labEx ∧
      xEx (labEx 4) - xEx (labEx 3) = (-1 : ℝ) • (xEx (labEx 1) - xEx (labEx 0)) + (-1 : ℝ) • wEx ∧
      (-1 : ℝ) ≠ 0 ∧
      0 < (1 : ℝ) * 1 ∧ 0 < (1 : ℝ) * (1 - ⟪xEx (labEx 4) - xEx (labEx 0), wEx⟫) ∧
      0 < (1 : ℝ) * (1 - ⟪xEx (labEx 5) - xEx (labEx 0), wEx⟫) ∧
      0 < (1 : ℝ) * (⟪xEx (labEx 1) - xEx (labEx 0), wEx⟫ - 1) ∧
      0 < (1 : ℝ) * (⟪xEx (labEx 2) - xEx (labEx 0), wEx⟫ - 1) ∧
      0 < (1 : ℝ) * (⟪xEx (labEx 3) - xEx (labEx 0), wEx⟫ - 1) := by
  have hl : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have v0 : labEx 0 = 0 := by decide
  have v1 : labEx 1 = 1 := by decide
  have v2 : labEx 2 = 2 := by decide
  have v3 : labEx 3 = 3 := by decide
  have v4 : labEx 4 = 4 := by decide
  have v5 : labEx 5 = 5 := by decide
  have a1 : (0 + 1 : ZMod 6) = 1 := by decide
  have a2 : (1 + 1 : ZMod 6) = 2 := by decide
  have a3 : (2 + 1 : ZMod 6) = 3 := by decide
  have a4 : (3 + 1 : ZMod 6) = 4 := by decide
  have a5 : (4 + 1 : ZMod 6) = 5 := by decide
  have a0 : (5 + 1 : ZMod 6) = 0 := by decide
  refine ⟨labEx_inj, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i h0 h1
    rcases hl i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, a4, a5, v0, v1, v2, v3, v4, v5] at h0 h1 ⊢ <;>
      fin_cases m <;> first | exact (h0 rfl).elim | exact (h1 rfl).elim |
        norm_num [xEx, wEx, Split.det3]
  · intro m hm
    fin_cases m
    · exact absurd v0.symm (hm 0)
    · exact absurd v1.symm (hm 1)
    · exact absurd v2.symm (hm 2)
    · exact absurd v3.symm (hm 3)
    · exact absurd v4.symm (hm 4)
    · exact absurd v5.symm (hm 5)
    · refine ⟨xEx 0, mem_image_of_mem _ (mem_univ _), xEx 1, mem_image_of_mem _ (mem_univ _),
        xEx 3, mem_image_of_mem _ (mem_univ _), ?_⟩
      simp [xEx, wEx, Split.det3]; norm_num
  · rw [v0, v1, v3, v4]; ext i; fin_cases i <;> norm_num [xEx, wEx]
  all_goals simp only [v0, v1, v2, v3, v4, v5]; simp [xEx, wEx, inner3]

end Minimality.PEFree
