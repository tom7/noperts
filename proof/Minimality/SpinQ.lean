module

public import Minimality.PEFree

@[expose] public section

/-!
# Finite-spin quad certificate (Astra A12, spec `SpinQuadFree` of astraT12) as a `Gen.FreeAny` lemma

At a view `ν = ρ w` parallel to the quad plane `0 3 4 5` (`w = N + λ M`, `M = x 4 - x 0`, `N = x 5 - x 0`) the
rim is `1-2-5-3-4-6` with `5, 3, 4` (and the hidden `0`) projecting onto one line.  The motion
`ω = e × w + μ e`, velocity `vel y = ω × (y - x 1) + T e` (`e = x 2 - x 1`), with every rim row off the
edge `12` strictly positive at `ν`, becomes a free view at `ν - k ρ E0` (`E0 = x 0 - x 1`) with the extra
translation `k E0`, `k → 0+`: all rows and corners are quadratics in `k`; corner `3` and the side `5 → 4` of
the hiding triangle `1 5 4` have constant term `0` and linear term (H4); the two rows of the edge `12` are
`k det3 e E0 ν` and `k (1 + |e|²) det3 e E0 ν`.

The general engine `lexRim_freeAny` (any rim length) takes lexicographically positive corners, rows and
hiding triangles of a tilt `w + ε w1` and a motion polynomial in `ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.SpinQ

open Minimality Minimality.Split Minimality.PEFree

/-! ## Lexicographic engine -/

/-- A determinant `det3 A B (w + ε w1)` is lexicographically positive in `ε`. -/
def LexDet1 (A B w w1 : ℝ³) : Prop :=
  0 < Split.det3 A B w ∨ (Split.det3 A B w = 0 ∧ 0 < Split.det3 A B w1)

theorem ev_lexDet {A B w w1 : ℝ³} (h : LexDet1 A B w w1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Split.det3 A B (w + ε • w1) := by
  have h' : 0 < Split.det3 A B w ∨ (Split.det3 A B w = 0 ∧ 0 < Split.det3 A B w1) ∨
      (Split.det3 A B w = 0 ∧ Split.det3 A B w1 = 0 ∧ (0 : ℝ) < 0) := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  filter_upwards [ev_pos_cubic (c3 := 0) h'] with ε hε
  have e : Split.det3 A B (w + ε • w1) =
      Split.det3 A B w + Split.det3 A B w1 * ε + 0 * ε ^ 2 + 0 * ε ^ 3 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; exact hε

theorem lexDet_of_pos {A B w w1 : ℝ³} (h : 0 < Split.det3 A B w) : LexDet1 A B w w1 := Or.inl h

theorem ev_tilt_rim_lex {n : ℕ} {x : Fin n → ℝ³} {P X Q : Fin n} {ω0 ω1 τ0 τ1 τ2 w w1 : ℝ³}
    (hc : LexDet1 (x Q - x X) (x P - x X) w w1)
    (h1 : LexPos (x Q - x X) (cross ω0 (x X) + τ0) (cross ω1 (x X) + τ1) τ2 w w1)
    (h2 : LexPos (x X - x P) (cross ω0 (x X) + τ0) (cross ω1 (x X) + τ1) τ2 w w1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert (univ.image x) (w + ε • w1) (ω0 + ε • ω1)
      (τ0 + ε • τ1 + ε ^ 2 • τ2) (x X) := by
  filter_upwards [ev_lexDet hc, ev_row h1, ev_row h2] with ε a b c
  exact Or.inl ⟨x P, mem_image_of_mem _ (mem_univ _), x Q, mem_image_of_mem _ (mem_univ _), a, b, c⟩

theorem ev_tilt_tri_lex {V : Finset ℝ³} {y w w1 : ℝ³} (ω τ : ℝ → ℝ³)
    (h : ∃ p ∈ V, ∃ q ∈ V, ∃ r ∈ V, LexDet1 (q - p) (r - p) w w1 ∧ LexDet1 (q - p) (y - p) w w1 ∧
      LexDet1 (r - q) (y - q) w w1 ∧ LexDet1 (p - r) (y - r) w w1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert V (w + ε • w1) (ω ε) (τ ε) y := by
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ := h
  filter_upwards [ev_lexDet h1, ev_lexDet h2, ev_lexDet h3, ev_lexDet h4] with ε a b c d
  exact Or.inr ⟨p, hp, q, hq, r, hr, a, b, c, d⟩

/-- **Lexicographic rim certificate.**  A cyclic rim `lab` (any length) with every corner, every row of the
motion `(ω0 + ε ω1, τ0 + ε τ1 + ε² τ2)` and every hiding triangle lexicographically positive along the tilt
`w + ε w1` gives a first-order free view. -/
theorem lexRim_freeAny {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (lab : ZMod k → Fin n)
    (w w1 ω0 ω1 τ0 τ1 τ2 : ℝ³)
    (hC : ∀ i, LexDet1 (x (lab (i + 1)) - x (lab i)) (x (lab (i - 1)) - x (lab i)) w w1)
    (hout : ∀ i, LexPos (x (lab (i + 1)) - x (lab i)) (cross ω0 (x (lab i)) + τ0)
      (cross ω1 (x (lab i)) + τ1) τ2 w w1)
    (hin : ∀ i, LexPos (x (lab i) - x (lab (i - 1))) (cross ω0 (x (lab i)) + τ0)
      (cross ω1 (x (lab i)) + τ1) τ2 w w1)
    (hhid : ∀ m, (∀ i, m ≠ lab i) → ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      LexDet1 (q - p) (r - p) w w1 ∧ LexDet1 (q - p) (x m - p) w w1 ∧
      LexDet1 (r - q) (x m - q) w w1 ∧ LexDet1 (p - r) (x m - r) w w1) :
    Gen.FreeAny x := by
  have hall : ∀ m : Fin n, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Split.TiltCert (univ.image x) (w + ε • w1)
      (ω0 + ε • ω1) (τ0 + ε • τ1 + ε ^ 2 • τ2) (x m) := by
    intro m
    by_cases hm : ∃ i, m = lab i
    · obtain ⟨i, rfl⟩ := hm
      exact ev_tilt_rim_lex (P := lab (i - 1)) (Q := lab (i + 1)) (hC i) (hout i) (hin i)
    · push Not at hm
      exact ev_tilt_tri_lex (fun ε => ω0 + ε • ω1) (fun ε => τ0 + ε • τ1 + ε ^ 2 • τ2) (hhid m hm)
  have hev := (Filter.eventually_all.2 hall).and (ev_lexDet (hC 0))
  obtain ⟨ε, hε, hc⟩ := hev.exists
  refine ⟨w + ε • w1, det3_ne_zero_of_pos hc, ω0 + ε • ω1, τ0 + ε • τ1 + ε ^ 2 • τ2, ?_⟩
  intro y hy
  obtain ⟨m, -, rfl⟩ := mem_image.1 hy
  exact hε m

/-! ## The spin rows -/

theorem sdet3_smul_right (A B w : ℝ³) (c : ℝ) : Split.det3 A B (c • w) = c * Split.det3 A B w := by
  simp only [Split.det3, PiLp.smul_apply, smul_eq_mul]; ring

/-- The rows of the edge `12` (at `x 1 + a e`, `a ≥ 0`): order `0` vanishes, order `1` is
`(1 + a |e|²) det3 e E0 ν`. -/
theorem spinRow12 (e w E0 X Y : ℝ³) (ρ μ T a : ℝ) (ha : 0 ≤ a) (hY : Y = a • e)
    (hD : 0 < Split.det3 e E0 (ρ • w)) :
    LexPos e (cross (cross e w + μ • e) Y + T • e) (cross 0 X + E0) 0 (ρ • w) ((-ρ) • E0) := by
  subst hY
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · simp only [Split.det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · have e1 : Split.det3 e (cross 0 X + E0) (ρ • w) +
        Split.det3 e (cross (cross e w + μ • e) (a • e) + T • e) ((-ρ) • E0) =
        (1 + a * ⟪e, e⟫) * Split.det3 e E0 (ρ • w) := by
      simp only [Split.det3, inner3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
    rw [e1]
    have h1 : 0 < 1 + a * ⟪e, e⟫ := by
      have := real_inner_self_nonneg (x := e); nlinarith
    exact mul_pos h1 hD

/-- **Spin quad certificate, general form.**  Rim `lab 0 .. lab 5` (`= 1, 2, 5, 3, 4, 6`), hidden point
`o` (`= 0`), `e = x (lab 1) - x (lab 0)`, `E0 = x o - x (lab 0)`, view `ν = ρ w`.  Hypotheses: (D)
`det3 e E0 ν > 0`; (H1) strict corners except at `lab 3`; (H2) the ten rows off the edge `lab 0 → lab 1`
of `vel y = (e × w + μ e) × (y - x (lab 0)) + T e`; (H3) the triangle `lab 0, lab 2, lab 4` has positive
orientation and `x o` strictly inside its sides `lab 0 → lab 2`, `lab 4 → lab 0`; (Z) corner `lab 3` and
side `lab 2 → lab 4` through `x o` are flat at `w`; (H4) their tilt derivatives along `-ρ E0` are positive;
every other point strictly hidden. -/
theorem spinQuad_freeAny_gen {n : ℕ} (x : Fin n → ℝ³) (lab : ZMod 6 → Fin n) (o : Fin n) (w : ℝ³)
    (ρ μ T : ℝ)
    (hD : 0 < Split.det3 (x (lab 1) - x (lab 0)) (x o - x (lab 0)) (ρ • w))
    (hC : ∀ i : ZMod 6, i ≠ 3 →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (i - 1)) - x (lab i)) (ρ • w))
    (hout : ∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (lab (i + 1)) - x (lab i))
      (cross (cross (x (lab 1) - x (lab 0)) w + μ • (x (lab 1) - x (lab 0))) (x (lab i) - x (lab 0)) +
        T • (x (lab 1) - x (lab 0))) (ρ • w))
    (hin : ∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (lab i) - x (lab (i - 1)))
      (cross (cross (x (lab 1) - x (lab 0)) w + μ • (x (lab 1) - x (lab 0))) (x (lab i) - x (lab 0)) +
        T • (x (lab 1) - x (lab 0))) (ρ • w))
    (hT1 : 0 < Split.det3 (x (lab 2) - x (lab 0)) (x (lab 4) - x (lab 0)) (ρ • w))
    (hT2 : 0 < Split.det3 (x (lab 2) - x (lab 0)) (x o - x (lab 0)) (ρ • w))
    (hT3 : 0 < Split.det3 (x (lab 0) - x (lab 4)) (x o - x (lab 4)) (ρ • w))
    (hz3 : Split.det3 (x (lab 4) - x (lab 3)) (x (lab 2) - x (lab 3)) w = 0)
    (hz0 : Split.det3 (x (lab 4) - x (lab 2)) (x o - x (lab 2)) w = 0)
    (h4a : 0 < Split.det3 (x (lab 4) - x (lab 3)) (x (lab 2) - x (lab 3)) ((-ρ) • (x o - x (lab 0))))
    (h4b : 0 < Split.det3 (x (lab 4) - x (lab 2)) (x o - x (lab 2)) ((-ρ) • (x o - x (lab 0))))
    (hhid : ∀ m, (∀ i, m ≠ lab i) → m ≠ o → ∃ p ∈ univ.image x, ∃ q ∈ univ.image x,
      ∃ r ∈ univ.image x, 0 < Split.det3 (q - p) (r - p) (ρ • w) ∧
        0 < Split.det3 (q - p) (x m - p) (ρ • w) ∧ 0 < Split.det3 (r - q) (x m - q) (ρ • w) ∧
        0 < Split.det3 (p - r) (x m - r) (ρ • w)) :
    Gen.FreeAny x := by
  set e := x (lab 1) - x (lab 0) with he
  set E0 := x o - x (lab 0) with hE0
  set ω0 := cross e w + μ • e with hω0
  have hvel : ∀ X : ℝ³, cross ω0 X + (T • e - cross ω0 (x (lab 0))) =
      cross ω0 (X - x (lab 0)) + T • e := by
    intro X; rw [cross_sub_right]; abel
  have a31 : (3 + 1 : ZMod 6) = 4 := by decide
  have a3m : (3 - 1 : ZMod 6) = 2 := by decide
  have a01 : (0 + 1 : ZMod 6) = 1 := by decide
  have a11 : (1 - 1 : ZMod 6) = 0 := by decide
  refine lexRim_freeAny x lab (ρ • w) ((-ρ) • E0) ω0 0 (T • e - cross ω0 (x (lab 0))) E0 0
    ?_ ?_ ?_ ?_
  · intro i
    by_cases h3 : i = 3
    · subst h3
      rw [a31, a3m]
      exact Or.inr ⟨by rw [sdet3_smul_right, hz3, mul_zero], h4a⟩
    · exact Or.inl (hC i h3)
  · intro i
    by_cases h0 : i = 0
    · subst h0
      rw [a01, ← he, hvel]
      exact spinRow12 e w E0 _ _ ρ μ T 0 le_rfl (by rw [sub_self, zero_smul]) hD
    · exact Or.inl (by rw [hvel]; exact hout i h0)
  · intro i
    by_cases h1 : i = 1
    · subst h1
      rw [a11, ← he, hvel]
      exact spinRow12 e w E0 _ _ ρ μ T 1 zero_le_one (one_smul ℝ e).symm hD
    · exact Or.inl (by rw [hvel]; exact hin i h1)
  · intro m hm
    by_cases hmo : m = o
    · subst hmo
      refine ⟨x (lab 0), mem_image_of_mem _ (mem_univ _), x (lab 2), mem_image_of_mem _ (mem_univ _),
        x (lab 4), mem_image_of_mem _ (mem_univ _), Or.inl hT1, Or.inl hT2, ?_, Or.inl hT3⟩
      exact Or.inr ⟨by rw [sdet3_smul_right, hz0, mul_zero], h4b⟩
    · obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ := hhid m hm hmo
      exact ⟨p, hp, q, hq, r, hr, Or.inl h1, Or.inl h2, Or.inl h3, Or.inl h4⟩

/-- **`spinQuad_freeAny`** (spec `SpinQuadFree`, frame-free).  The quad relation
`x (lab 3) - x o = s M + t N` and the view `w = N + λ M` (`M = x (lab 4) - x o`, `N = x (lab 2) - x o`) make
corner `lab 3` and the side through `x o` flat; (H1)-(H4) as in `spinQuad_freeAny_gen`. -/
theorem spinQuad_freeAny {n : ℕ} (x : Fin n → ℝ³) (lab : ZMod 6 → Fin n) (o : Fin n) (w : ℝ³)
    (s t lam ρ μ T : ℝ)
    (hx3 : x (lab 3) - x o = s • (x (lab 4) - x o) + t • (x (lab 2) - x o))
    (hw : w = (x (lab 2) - x o) + lam • (x (lab 4) - x o))
    (hD : 0 < Split.det3 (x (lab 1) - x (lab 0)) (x o - x (lab 0)) (ρ • w))
    (hC : ∀ i : ZMod 6, i ≠ 3 →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (i - 1)) - x (lab i)) (ρ • w))
    (hout : ∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (lab (i + 1)) - x (lab i))
      (cross (cross (x (lab 1) - x (lab 0)) w + μ • (x (lab 1) - x (lab 0))) (x (lab i) - x (lab 0)) +
        T • (x (lab 1) - x (lab 0))) (ρ • w))
    (hin : ∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (lab i) - x (lab (i - 1)))
      (cross (cross (x (lab 1) - x (lab 0)) w + μ • (x (lab 1) - x (lab 0))) (x (lab i) - x (lab 0)) +
        T • (x (lab 1) - x (lab 0))) (ρ • w))
    (hT1 : 0 < Split.det3 (x (lab 2) - x (lab 0)) (x (lab 4) - x (lab 0)) (ρ • w))
    (hT2 : 0 < Split.det3 (x (lab 2) - x (lab 0)) (x o - x (lab 0)) (ρ • w))
    (hT3 : 0 < Split.det3 (x (lab 0) - x (lab 4)) (x o - x (lab 4)) (ρ • w))
    (h4a : 0 < Split.det3 (x (lab 4) - x (lab 3)) (x (lab 2) - x (lab 3)) ((-ρ) • (x o - x (lab 0))))
    (h4b : 0 < Split.det3 (x (lab 4) - x (lab 2)) (x o - x (lab 2)) ((-ρ) • (x o - x (lab 0))))
    (hhid : ∀ m, (∀ i, m ≠ lab i) → m ≠ o → ∃ p ∈ univ.image x, ∃ q ∈ univ.image x,
      ∃ r ∈ univ.image x, 0 < Split.det3 (q - p) (r - p) (ρ • w) ∧
        0 < Split.det3 (q - p) (x m - p) (ρ • w) ∧ 0 < Split.det3 (r - q) (x m - q) (ρ • w) ∧
        0 < Split.det3 (p - r) (x m - r) (ρ • w)) :
    Gen.FreeAny x := by
  have h3 : x (lab 3) = x o + s • (x (lab 4) - x o) + t • (x (lab 2) - x o) := by
    rw [add_assoc, ← hx3]; abel
  refine spinQuad_freeAny_gen x lab o w ρ μ T hD hC hout hin hT1 hT2 hT3 ?_ ?_ h4a h4b hhid
  · rw [hw, h3]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [hw]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ## Type 24 -/

section Type24

open Minimality.H21 Minimality.T24.SAT

/-- The frame identity behind "(H4) is automatic": `det3 E1 E0 w · det3 M N E0 = det24² · l · J`. -/
theorem frame_id (E0 E1 E2 : ℝ³) (a b c d e f lam : ℝ) :
    Split.det3 E1 E0 ((d - 1 + lam * (a - 1)) • E0 + (e + lam * b) • E1 + (f + lam * c) • E2) *
      Split.det3 ((a - 1) • E0 + b • E1 + c • E2) ((d - 1) • E0 + e • E1 + f • E2) E0 =
      Split.det3 E0 E1 E2 ^ 2 * ((f + lam * c) * (c * e - b * f)) := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **`spinQuad_freeAny24`**: type 24, rim `T24.SF.cB = 1-2-5-3-4-6`, hidden `0`, quad relation
`x 3 - x 0 = s M + t N` with `s + t > 1`, view `w = N + λ M` with `J = c e - b f > 0` and
`l = f + λ c > 0` (oblique coordinates `b = X2(4)`, `c = X6(4)`, `e = X2(5)`, `f = X6(5)`): (H4) holds, so
(D), (H1)-(H3) give `Gen.FreeAny x`. -/
theorem spinQuad_freeAny24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (s t lam ρ μ T : ℝ)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (hw : w = (x 5 - x 0) + lam • (x 4 - x 0))
    (hJ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)
    (hl : 0 < oblX6 x 5 + lam * oblX6 x 4)
    (hD : 0 < Split.det3 (x 2 - x 1) (x 0 - x 1) (ρ • w))
    (hC : ∀ i : ZMod 6, i ≠ 3 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (x (T24.SF.cB (i - 1)) - x (T24.SF.cB i)) (ρ • w))
    (hout : ∀ i : ZMod 6, i ≠ 0 → 0 < Split.det3 (x (T24.SF.cB (i + 1)) - x (T24.SF.cB i))
      (cross (cross (x 2 - x 1) w + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1)) (ρ • w))
    (hin : ∀ i : ZMod 6, i ≠ 1 → 0 < Split.det3 (x (T24.SF.cB i) - x (T24.SF.cB (i - 1)))
      (cross (cross (x 2 - x 1) w + μ • (x 2 - x 1)) (x (T24.SF.cB i) - x 1) + T • (x 2 - x 1)) (ρ • w))
    (hT1 : 0 < Split.det3 (x 5 - x 1) (x 4 - x 1) (ρ • w))
    (hT2 : 0 < Split.det3 (x 5 - x 1) (x 0 - x 1) (ρ • w))
    (hT3 : 0 < Split.det3 (x 1 - x 4) (x 0 - x 4) (ρ • w)) :
    Gen.FreeAny x := by
  have c0 : T24.SF.cB 0 = 1 := by decide
  have c1 : T24.SF.cB 1 = 2 := by decide
  have c2 : T24.SF.cB 2 = 5 := by decide
  have c3 : T24.SF.cB 3 = 3 := by decide
  have c4 : T24.SF.cB 4 = 4 := by decide
  -- (H4) from the frame identity
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  set d := oblX0 x 5
  set e := oblX2 x 5
  set f := oblX6 x 5
  have r4 := T24.Cell.w2oc_rep F 4
  have r5 := T24.Cell.w2oc_rep F 5
  have hM : (a - 1) • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) = x 4 - x 0 := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, r4]; module
  have hN : (d - 1) • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1) = x 5 - x 0 := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, r5]; module
  have hW : (d - 1 + lam * (a - 1)) • (x 0 - x 1) + (e + lam * b) • (x 2 - x 1) +
      (f + lam * c) • (x 6 - x 1) = w := by
    rw [hw, ← hM, ← hN]; module
  have key := frame_id (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) a b c d e f lam
  rw [hW, hM, hN] at key
  have h24 : det24 x ≠ 0 := by
    intro h0
    have : c * e - b * f = 0 := by simp only [c, e, b, f, oblX2, oblX6, h0, div_zero]; ring
    linarith
  have h24' : det24 x = Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det24, vol3, Split.det3]; ring
  have hρ : ρ * Split.det3 (x 2 - x 1) (x 0 - x 1) w > 0 := by rwa [sdet3_smul_right] at hD
  have hQ : 0 < ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) := by
    have hp : 0 < (ρ * Split.det3 (x 2 - x 1) (x 0 - x 1) w) *
        (ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1)) := by
      have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ
      have e1 : (ρ * Split.det3 (x 2 - x 1) (x 0 - x 1) w) *
          (ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1)) =
          (ρ * det24 x) ^ 2 * ((f + lam * c) * (c * e - b * f)) := by
        rw [h24', mul_pow]; linear_combination ρ ^ 2 * key
      rw [e1]
      exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hρ0 h24))))
        (mul_pos hl hJ)
    exact pos_of_mul_pos_right hp hρ.le
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [add_assoc, ← hx3]; abel
  refine spinQuad_freeAny_gen x T24.SF.cB 0 w ρ μ T ?_ hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [c0, c1]; exact hD
  · rw [c0, c1]; exact hout
  · rw [c0, c1]; exact hin
  · rw [c0, c2, c4]; exact hT1
  · rw [c0, c2]; exact hT2
  · rw [c0, c4]; exact hT3
  · rw [c4, c3, c2, hw, h3]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [c4, c2, hw]
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [c4, c3, c2, c0, h3]
    have e1 : Split.det3 (x 4 - (x 0 + s • (x 4 - x 0) + t • (x 5 - x 0)))
        (x 5 - (x 0 + s • (x 4 - x 0) + t • (x 5 - x 0))) ((-ρ) • (x 0 - x 1)) =
        (s + t - 1) * (ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1)) := by
      simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1]; exact mul_pos (by linarith) hQ
  · rw [c4, c2, c0]
    have e1 : Split.det3 (x 4 - x 5) (x 0 - x 5) ((-ρ) • (x 0 - x 1)) =
        ρ * Split.det3 (x 4 - x 0) (x 5 - x 0) (x 0 - x 1) := by
      simp only [Split.det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1]; exact hQ
  · intro m hm hm0
    exfalso
    have : ∀ m : Fin 7, (∀ i : ZMod 6, m ≠ T24.SF.cB i) → m ≠ 0 → False := by decide
    exact this m hm hm0

end Type24

/-! ## Satisfiability: an explicit instance of `spinQuad_freeAny` -/

/-- Screen rim `1 (0,0)`, `2 (1,0)`, `5 (2,1)`, `3 (7/5,8/5)`, `4 (1,2)`, `6 (-1,1)` (counterclockwise, `5, 3, 4`
on one line), hidden `0 (3/2,3/2)` on the side `5 4`; depths `z = 0, 0, 2, 17/10, 1, 2, 0` for `0 .. 6`;
quad relation `s = 7/10`, `t = 1/2`; `w = N + M = (0,0,3)`, `ρ = 1/3`, `μ = -3/10`, `T = 33/20`.  The edge
`4 → 6` falls (as at the type-24 pinch, `z 4 > z 6` but the rows of `34` and `46` at `4` need `μ ≠ 0`). -/
noncomputable def xSQ : Fin 7 → ℝ³ :=
  ![!₂[3/2, 3/2, 0], !₂[0, 0, 0], !₂[1, 0, 2], !₂[7/5, 8/5, 17/10], !₂[1, 2, 1], !₂[2, 1, 2], !₂[-1, 1, 0]]
def labQ : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
noncomputable def wSQ : ℝ³ := !₂[0, 0, 3]

theorem spinQuad_instance : Gen.FreeAny xSQ := by
  have hl : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have v0 : labQ 0 = 1 := by decide
  have v1 : labQ 1 = 2 := by decide
  have v2 : labQ 2 = 5 := by decide
  have v3 : labQ 3 = 3 := by decide
  have v4 : labQ 4 = 4 := by decide
  have v5 : labQ 5 = 6 := by decide
  have a1 : (0 + 1 : ZMod 6) = 1 := by decide
  have a2 : (1 + 1 : ZMod 6) = 2 := by decide
  have a3 : (2 + 1 : ZMod 6) = 3 := by decide
  have a4 : (3 + 1 : ZMod 6) = 4 := by decide
  have a5 : (4 + 1 : ZMod 6) = 5 := by decide
  have a0 : (5 + 1 : ZMod 6) = 0 := by decide
  have b5 : (0 - 1 : ZMod 6) = 5 := by decide
  have b0 : (1 - 1 : ZMod 6) = 0 := by decide
  have b1 : (2 - 1 : ZMod 6) = 1 := by decide
  have b2 : (3 - 1 : ZMod 6) = 2 := by decide
  have b3 : (4 - 1 : ZMod 6) = 3 := by decide
  have b4 : (5 - 1 : ZMod 6) = 4 := by decide
  refine spinQuad_freeAny xSQ labQ 0 wSQ (7/10) (1/2) 1 (1/3) (-3/10) (33/20) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [v3, v4, v2]; ext i; fin_cases i <;> norm_num [xSQ]
  · rw [v2, v4]; ext i; fin_cases i <;> norm_num [xSQ, wSQ]
  · rw [v0, v1]; norm_num [xSQ, wSQ, Split.det3]
  all_goals first
    | (intro i hi
       rcases hl i with rfl | rfl | rfl | rfl | rfl | rfl <;>
         first
         | exact absurd rfl hi
         | simp only [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, v0, v1, v2, v3, v4, v5]
           norm_num [xSQ, wSQ, Split.det3])
    | (intro m hm hmo
       exfalso
       have : ∀ m : Fin 7, (∀ i : ZMod 6, m ≠ labQ i) → m ≠ 0 → False := by decide
       exact this m hm hmo)
    | (simp only [v0, v2, v3, v4]; norm_num [xSQ, wSQ, Split.det3])

end Minimality.SpinQ
