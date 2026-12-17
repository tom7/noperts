module

public import Minimality.SpinCuts

@[expose] public section

/-!
# SpinBridge: A14's closed-form scalars and the change of variables `(T, h) ↦ (μ, T)` into `SpinRows0`

Frame `E0 = x 0 - x 1`, `E1 = x 2 - x 1`, `E2 = x 6 - x 1`; oblique coordinates `x 3 = (p,q,r)`, `x 4 = (a,b,c)`,
`x 5 = (d,e,f)`; Gram entries `g, X, Y` and `i, j, k` (minus the off-diagonal inner products).  Every rim row of
`SpinRows0 x μ T` at `μ = -h Δ / δ` (`δ = det24 x`) equals `Δ X κ (z + h Q - T)` with the edge slope `κ` and the A14
scalar `Q` of the row (`row_coord`, `rowpos` and the four pure identities `id25`, `idq`, `id46`, `id61`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.SpinBridgeA14

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.SpinQ Minimality.PEFree
  Minimality.PinchS Minimality.SpinCuts

/-- A14 input data: oblique coordinates of `x 3, x 4, x 5` and the frame Gram entries. -/
structure In where
  p : ℝ
  q : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  X : ℝ
  Y : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

/-- The A14 data of `x` (frame at `x 1`: `E0 = x 0 - x 1`, `E1 = x 2 - x 1`, `E2 = x 6 - x 1`). -/
noncomputable def inp (x : Fin 7 → ℝ³) : In where
  p := oblX0 x 3
  q := oblX2 x 3
  r := oblX6 x 3
  a := oblX0 x 4
  b := oblX2 x 4
  c := oblX6 x 4
  d := oblX0 x 5
  e := oblX2 x 5
  f := oblX6 x 5
  g := ⟪x 0 - x 1, x 0 - x 1⟫
  X := ⟪x 2 - x 1, x 2 - x 1⟫
  Y := ⟪x 6 - x 1, x 6 - x 1⟫
  i := -⟪x 0 - x 1, x 2 - x 1⟫
  j := -⟪x 0 - x 1, x 6 - x 1⟫
  k := -⟪x 2 - x 1, x 6 - x 1⟫

namespace In

variable (P : In)

noncomputable def u : ℝ := 1 - P.d
noncomputable def D : ℝ := 1 - P.a
noncomputable def J : ℝ := P.c * P.e - P.b * P.f
noncomputable def V : ℝ := P.u * P.c - P.D * P.f
noncomputable def Z : ℝ := P.D * P.e - P.b * P.u
noncomputable def v : ℝ := P.V / P.J
noncomputable def l : ℝ := P.Z / P.J
noncomputable def al : ℝ := P.g - P.i ^ 2 / P.X
noncomputable def be : ℝ := P.j + P.i * P.k / P.X
noncomputable def ga : ℝ := P.Y - P.k ^ 2 / P.X
noncomputable def Dl : ℝ := P.al * P.ga - P.be ^ 2
noncomputable def I : ℝ := P.i / P.X
noncomputable def K : ℝ := P.k / P.X
noncomputable def R0 (y0 y2 : ℝ) : ℝ := P.ga * y2 - P.be * y0
noncomputable def R2 (y0 y2 : ℝ) : ℝ := P.be * y2 - P.al * y0
noncomputable def R1 (y0 y2 : ℝ) : ℝ := P.I * P.R0 y0 y2 + P.K * P.R2 y0 y2
noncomputable def L0 : ℝ := P.al * P.u + P.be * P.f
noncomputable def R0p : ℝ := P.be * P.u + P.ga * P.f
noncomputable def W (y0 y2 : ℝ) : ℝ := P.R0p * y2 - P.L0 * y0
noncomputable def S (y0 y2 : ℝ) : ℝ := P.R1 y0 y2 + (P.e / P.u) * P.R0 y0 y2
noncomputable def Pq (y0 y2 : ℝ) : ℝ := P.R1 y0 y2 + (1 / P.v) * P.R0 y0 y2 + (P.l / P.v) * P.R2 y0 y2
noncomputable def n : ℝ := (P.d + P.e - 1) / P.f
noncomputable def A0 : ℝ := P.l / (P.v * P.u)
noncomputable def B0 : ℝ := P.n / P.u
noncomputable def K46 : ℝ := P.a * P.f + (P.c - 1) * P.u
noncomputable def C0 : ℝ := (P.a * P.e + P.b * P.u) / (P.u * P.K46)
noncomputable def m6 : ℝ := (P.e / P.u + P.I) * P.ga + P.K * P.be
noncomputable def d6 : ℝ := (P.e / P.u + P.I) * P.be + P.K * P.al
/-- Gram form in frame coordinates. -/
noncomputable def ip (x0 x1 x2 y0 y1 y2 : ℝ) : ℝ :=
  P.g * x0 * y0 - P.i * (x0 * y1 + x1 * y0) - P.j * (x0 * y2 + x2 * y0) + P.X * x1 * y1 -
    P.k * (x1 * y2 + x2 * y1) + P.Y * x2 * y2
/-- Depth `z(y) = yᵀ G N`, `N = x 5 - x 0 = (-u, e, f)`. -/
noncomputable def z (y0 y1 y2 : ℝ) : ℝ := P.ip y0 y1 y2 (-P.u) P.e P.f
noncomputable def E : ℝ := P.z 0 1 0
noncomputable def B : ℝ := P.z 0 0 1
noncomputable def z0 : ℝ := P.z 1 0 0
noncomputable def z3 : ℝ := P.z P.p P.q P.r
noncomputable def z4 : ℝ := P.z P.a P.b P.c
noncomputable def z5 : ℝ := P.z P.d P.e P.f
noncomputable def P0 : ℝ := P.Pq 1 0
noncomputable def P3 : ℝ := P.Pq P.p P.r
noncomputable def P4 : ℝ := P.Pq P.a P.c
noncomputable def P5 : ℝ := P.Pq P.d P.f
noncomputable def W4 : ℝ := P.W P.a P.c
noncomputable def U5 : ℝ := P.S P.d P.f - P.B0 * P.W P.d P.f
noncomputable def L4 : ℝ := P.S P.a P.c - P.C0 * P.W4
noncomputable def L6 : ℝ := P.S 0 1 - P.C0 * P.R0p
/-- The `μ` coefficient of a row, `⟪A, Y⟫ ⟪E1, N⟫ - ⟪A, E1⟫ ⟪Y, N⟫`, in coordinates. -/
noncomputable def Mf (a0 a1 a2 y0 y1 y2 : ℝ) : ℝ :=
  P.ip a0 a1 a2 y0 y1 y2 * P.ip 0 1 0 (-P.u) P.e P.f - P.ip a0 a1 a2 0 1 0 * P.ip y0 y1 y2 (-P.u) P.e P.f

/-! ## Pure identities (A14 sec. 2) -/

theorem id61 (hX : P.X ≠ 0) (hu : P.u ≠ 0) (y0 y1 y2 : ℝ) :
    P.Mf 0 0 (-1) y0 y1 y2 = P.X * (-P.u) * P.S y0 y2 := by
  simp only [Mf, ip, S, R1, R0, R2, I, K, al, be, ga]
  field_simp
  simp only [u] at hu ⊢
  ring

theorem id25 (hX : P.X ≠ 0) (hu : P.u ≠ 0) (hf : P.f ≠ 0) (y0 y1 y2 : ℝ) :
    P.Mf P.d (P.e - 1) P.f y0 y1 y2 = P.X * P.f * (P.S y0 y2 - P.B0 * P.W y0 y2) := by
  simp only [Mf, ip, S, R1, R0, R2, I, K, al, be, ga, B0, n, W, R0p, L0]
  simp only [u] at hu ⊢
  field_simp
  ring

theorem idq (hX : P.X ≠ 0) (hV : P.V ≠ 0) (hJ : P.J ≠ 0) (y0 y1 y2 : ℝ) :
    P.Mf (-P.D) P.b P.c y0 y1 y2 = P.X * P.V * P.Pq y0 y2 := by
  have hv : P.v ≠ 0 := div_ne_zero hV hJ
  simp only [Pq, v, l]
  simp only [Mf, ip, R1, R0, R2, I, K, al, be, ga]
  field_simp
  simp only [V, Z, J, u, D]
  ring

theorem id46 (hX : P.X ≠ 0) (hu : P.u ≠ 0) (hK : P.K46 ≠ 0) (y0 y1 y2 : ℝ) :
    P.Mf (-P.a) (-P.b) (1 - P.c) y0 y1 y2 = P.X * (-P.K46) * (P.S y0 y2 - P.C0 * P.W y0 y2) := by
  simp only [C0]
  simp only [Mf, ip, S, R1, R0, R2, I, K, al, be, ga, W, R0p, L0]
  field_simp
  simp only [K46, u] at hK hu ⊢
  ring

theorem idPSW (hX : P.X ≠ 0) (hu : P.u ≠ 0) (hV : P.V ≠ 0) (hJ : P.J ≠ 0) (y0 y2 : ℝ) :
    P.Pq y0 y2 = P.S y0 y2 + P.A0 * P.W y0 y2 := by
  have hv : P.v ≠ 0 := div_ne_zero hV hJ
  simp only [Pq, A0, v, l]
  simp only [S, R1, R0, R2, I, K, al, be, ga, W, R0p, L0]
  field_simp
  simp only [V, Z, J, u, D] at hu hV hJ ⊢
  ring

theorem idS (hX : P.X ≠ 0) (hu : P.u ≠ 0) (y0 y2 : ℝ) :
    P.S y0 y2 = P.m6 * y2 - P.d6 * y0 := by
  simp only [S, m6, d6, R1, R0, R2, I, K]
  field_simp
  ring

theorem idDl (hX : P.X ≠ 0) :
    P.X * P.Dl = P.g * (P.X * P.Y - P.k ^ 2) - P.i * (P.i * P.Y + P.j * P.k) -
      P.j * (P.i * P.k + P.X * P.j) := by
  simp only [Dl, al, be, ga]
  field_simp
  ring

end In

/-! ## Vector layer -/

theorem inner_comb3 (w0 w1 w2 : ℝ³) (a b c a' b' c' : ℝ) :
    ⟪a • w0 + b • w1 + c • w2, a' • w0 + b' • w1 + c' • w2⟫ =
      a * a' * ⟪w0, w0⟫ + (a * b' + b * a') * ⟪w0, w1⟫ + (a * c' + c * a') * ⟪w0, w2⟫
      + b * b' * ⟪w1, w1⟫ + (b * c' + c * b') * ⟪w1, w2⟫ + c * c' * ⟪w2, w2⟫ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm w1 w0, real_inner_comm w2 w0, real_inner_comm w2 w1]
  simp only [RCLike.conj_to_real]
  ring

theorem diff_rep {o u v E0 E1 E2 : ℝ³} {a b c a' b' c' : ℝ}
    (h1 : u - o = a • E0 + b • E1 + c • E2) (h2 : v - o = a' • E0 + b' • E1 + c' • E2) :
    u - v = (a - a') • E0 + (b - b') • E1 + (c - c') • E2 := by
  rw [show u - v = (u - o) - (v - o) by abel, h1, h2]; module

/-- A spin row in frame coordinates. -/
theorem row_coord (P : In) (E0 E1 E2 Av Yv wv : ℝ³) (a0 a1 a2 y0 y1 y2 w0 w1 w2 ρ μ T : ℝ)
    (hg : P.g = ⟪E0, E0⟫) (hX : P.X = ⟪E1, E1⟫) (hY : P.Y = ⟪E2, E2⟫) (hi : P.i = -⟪E0, E1⟫)
    (hj : P.j = -⟪E0, E2⟫) (hk : P.k = -⟪E1, E2⟫)
    (hA : Av = a0 • E0 + a1 • E1 + a2 • E2) (hYv : Yv = y0 • E0 + y1 • E1 + y2 • E2)
    (hw : wv = w0 • E0 + w1 • E1 + w2 • E2) :
    Split.det3 Av (cross (cross E1 wv + μ • E1) Yv + T • E1) (ρ • wv) =
      ρ * ((a0 * w2 - a2 * w0) * Split.det3 E0 E1 E2 * (T - P.ip w0 w1 w2 y0 y1 y2) +
        μ * (P.ip a0 a1 a2 y0 y1 y2 * P.ip 0 1 0 w0 w1 w2 - P.ip a0 a1 a2 0 1 0 * P.ip y0 y1 y2 w0 w1 w2)) := by
  rw [spinRow_formula]
  have e1 : E1 = (0 : ℝ) • E0 + (1 : ℝ) • E1 + (0 : ℝ) • E2 := by simp
  have hd : Split.det3 Av E1 wv = (a0 * w2 - a2 * w0) * Split.det3 E0 E1 E2 := by
    have := det3_obl3 E0 E1 E2 a0 a1 a2 0 1 0 w0 w1 w2
    rw [← e1, ← hA, ← hw] at this
    rw [this]; ring
  have iAY := inner_comb3 E0 E1 E2 a0 a1 a2 y0 y1 y2
  have iEw := inner_comb3 E0 E1 E2 0 1 0 w0 w1 w2
  have iAE := inner_comb3 E0 E1 E2 a0 a1 a2 0 1 0
  have iYw := inner_comb3 E0 E1 E2 y0 y1 y2 w0 w1 w2
  have iwY := inner_comb3 E0 E1 E2 w0 w1 w2 y0 y1 y2
  rw [← e1, ← hA, ← hYv, ← hw] at *
  rw [hd, iAY, iEw, iAE, iYw, iwY]
  simp only [In.ip, hg, hX, hY, hi, hj, hk]
  ring

/-- Scalar closing step of one row: `-δ (κ δ (T - z) - (h Δ / δ) M) = Δ X κ (z + h Q - T)`. -/
theorem rowpos {δ Dl X κ zz M Q h T : ℝ} (hδ : δ ≠ 0) (hd : δ ^ 2 = X * Dl) (hDl : 0 < Dl) (hX : 0 < X)
    (hM : M = X * κ * Q) (hpos : 0 < κ * (zz + h * Q - T)) :
    0 < -δ * (κ * δ * (T - zz) + -(h * Dl / δ) * M) := by
  have e : -δ * (κ * δ * (T - zz) + -(h * Dl / δ) * M) = Dl * X * (κ * (zz + h * Q - T)) := by
    rw [hM]; field_simp; linear_combination (-(κ * (T - zz))) * hd
  rw [e]; exact mul_pos (mul_pos hDl hX) hpos

theorem det3_sq (E0 E1 E2 : ℝ³) :
    Split.det3 E0 E1 E2 ^ 2 = ⟪E0, E0⟫ * (⟪E1, E1⟫ * ⟪E2, E2⟫ - ⟪E1, E2⟫ ^ 2) -
      ⟪E0, E1⟫ * (⟪E0, E1⟫ * ⟪E2, E2⟫ - ⟪E1, E2⟫ * ⟪E0, E2⟫) +
      ⟪E0, E2⟫ * (⟪E0, E1⟫ * ⟪E1, E2⟫ - ⟪E1, E1⟫ * ⟪E0, E2⟫) := by
  simp only [Split.det3, Split.inner3]; ring

/-! ## Frame facts on a type-24 shape -/

/-- Gram facts without OB1: `δ² = X Δ`, `X > 0`, `Δ > 0`, `α ≥ 0`, `γ ≥ 0`. -/
theorem gram_core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det24 x ^ 2 = (inp x).X * (inp x).Dl ∧ 0 < (inp x).X ∧ 0 < (inp x).Dl ∧ 0 ≤ (inp x).al ∧
      0 ≤ (inp x).ga := by
  have TT := Minimality.T24.M4.type24OfFac F
  have hne : det24 x ≠ 0 := TT.det_ne
  have h24 : det24 x = Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det24, vol3, Split.det3]; ring
  have hX0 : 0 ≤ (inp x).X := by simp only [inp]; exact real_inner_self_nonneg
  have hsq : det24 x ^ 2 = (inp x).g * ((inp x).X * (inp x).Y - (inp x).k ^ 2) -
      (inp x).i * ((inp x).i * (inp x).Y + (inp x).j * (inp x).k) -
      (inp x).j * ((inp x).i * (inp x).k + (inp x).X * (inp x).j) := by
    rw [h24, det3_sq]; simp only [inp]; ring
  have hpos : 0 < det24 x ^ 2 := by positivity
  have hX : 0 < (inp x).X := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hE : x 2 - x 1 = 0 := by
        have : ⟪x 2 - x 1, x 2 - x 1⟫ = 0 := by simpa [inp] using h.symm
        exact inner_self_eq_zero.1 this
      apply hne; rw [h24, hE]; simp [Split.det3]
  have hd : det24 x ^ 2 = (inp x).X * (inp x).Dl := by rw [hsq, In.idDl _ hX.ne']
  have hDl : 0 < (inp x).Dl := by
    have := hd ▸ hpos
    exact pos_of_mul_pos_right this hX.le
  have cs1 : (inp x).i ^ 2 ≤ (inp x).g * (inp x).X := by
    simp only [inp]; nlinarith [real_inner_mul_inner_self_le (x 0 - x 1) (x 2 - x 1)]
  have cs2 : (inp x).k ^ 2 ≤ (inp x).X * (inp x).Y := by
    simp only [inp]; nlinarith [real_inner_mul_inner_self_le (x 2 - x 1) (x 6 - x 1)]
  have hal0 : 0 ≤ (inp x).al := by
    simp only [In.al]; rw [sub_nonneg, div_le_iff₀ hX]; linarith
  have hga0 : 0 ≤ (inp x).ga := by
    simp only [In.ga]; rw [sub_nonneg, div_le_iff₀ hX]; linarith
  exact ⟨hd, hX, hDl, hal0, hga0⟩

/-- Gram facts: `δ² = X Δ`, `X > 0`, `Δ > 0`, `α > 0`, `γ > 0`, `β ≥ 0` (OB1), `i, j, k ≥ 0` (OB1). -/
theorem gram_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) :
    det24 x ^ 2 = (inp x).X * (inp x).Dl ∧ 0 < (inp x).X ∧ 0 < (inp x).Dl ∧ 0 < (inp x).al ∧
      0 < (inp x).ga ∧ 0 ≤ (inp x).be ∧ 0 ≤ (inp x).i ∧ 0 ≤ (inp x).j ∧ 0 ≤ (inp x).k := by
  obtain ⟨hd, hX, hDl, hal0, hga0⟩ := gram_core F
  obtain ⟨o1, o2, o3⟩ := hO
  have hi : 0 ≤ (inp x).i := by simp only [inp]; linarith
  have hj : 0 ≤ (inp x).j := by simp only [inp]; linarith
  have hk : 0 ≤ (inp x).k := by simp only [inp]; linarith
  have hbe : 0 ≤ (inp x).be := by
    simp only [In.be]; have : 0 ≤ (inp x).i * (inp x).k / (inp x).X := by positivity
    linarith
  have hag : 0 < (inp x).al * (inp x).ga := by
    have : (inp x).Dl = (inp x).al * (inp x).ga - (inp x).be ^ 2 := rfl
    nlinarith
  refine ⟨hd, hX, hDl, ?_, ?_, hbe, hi, hj, hk⟩
  · rcases hal0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hag; exact absurd hag (lt_irrefl 0)
  · rcases hga0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hag; exact absurd hag (lt_irrefl 0)

/-! ## The bridge -/

/-- **`SpinBridge` for A14's closed forms.**  Hypotheses: the type-24 face structure, the quad decomposition
with `0 < s < 1`, `d < 1`, `V > 0`, and the edge-46 slope `K46 = a f + (c - 1) u > 0` (A14 (3)). -/
theorem spinBridge_a14 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hs1 : s < 1)
    (hd1 : oblX0 x 5 < 1) (hV : 0 < (inp x).V) (hK : 0 < (inp x).K46) :
    SpinBridge x (inp x).E (inp x).B (inp x).z4 (inp x).z5 (inp x).z3 (inp x).m6 (inp x).L6 (inp x).L4
      (inp x).P4 (inp x).P5 (inp x).U5 (inp x).P3 := by
  intro h T hh hR
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hR
  have TT := Minimality.T24.M4.type24OfFac F
  have hne : det24 x ≠ 0 := TT.det_ne
  have h24 : det24 x = Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det24, vol3, Split.det3]; ring
  obtain ⟨hd, hX, hDl, -, -⟩ := gram_core F
  set P := inp x with hP
  have hf : 0 < P.f := TT.X6_pos (v := 5) (by decide)
  have hJ : 0 < P.J := PinchS2.j_pos F
  have hu : 0 < P.u := by simp only [In.u]; exact sub_pos.2 hd1
  obtain ⟨c3a, c3b, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hx3
  have hp : P.p = 1 + s * (P.a - 1) + t * (P.d - 1) := by simp only [hP, inp]; linarith
  have hq : P.q = s * P.b + t * P.e := c3b
  have hr : P.r = s * P.c + t * P.f := c3c
  set E0 := x 0 - x 1 with hE0
  set E1 := x 2 - x 1 with hE1
  set E2 := x 6 - x 1 with hE2
  have r4 : x 4 - x 1 = P.a • E0 + P.b • E1 + P.c • E2 := Minimality.T24.Cell.w2oc_rep F 4
  have r5 : x 5 - x 1 = P.d • E0 + P.e • E1 + P.f • E2 := Minimality.T24.Cell.w2oc_rep F 5
  have r3' : x 3 - x 1 = P.p • E0 + P.q • E1 + P.r • E2 := Minimality.T24.Cell.w2oc_rep F 3
  have r3 : x 3 - x 1 = (1 + s * (P.a - 1) + t * (P.d - 1)) • E0 + (s * P.b + t * P.e) • E1 +
      (s * P.c + t * P.f) • E2 := by rw [r3', hp, hq, hr]
  have r0 : x 0 - x 1 = (1 : ℝ) • E0 + (0 : ℝ) • E1 + (0 : ℝ) • E2 := by simp [E0]
  have r1 : x 1 - x 1 = (0 : ℝ) • E0 + (0 : ℝ) • E1 + (0 : ℝ) • E2 := by simp
  have r2 : x 2 - x 1 = (0 : ℝ) • E0 + (1 : ℝ) • E1 + (0 : ℝ) • E2 := by simp [E1]
  have r6 : x 6 - x 1 = (0 : ℝ) • E0 + (0 : ℝ) • E1 + (1 : ℝ) • E2 := by simp [E2]
  have rw50 := diff_rep r5 r0
  have gg : P.g = ⟪E0, E0⟫ := rfl
  have gX : P.X = ⟪E1, E1⟫ := rfl
  have gY : P.Y = ⟪E2, E2⟫ := rfl
  have gi : P.i = -⟪E0, E1⟫ := rfl
  have gj : P.j = -⟪E0, E2⟫ := rfl
  have gk : P.k = -⟪E1, E2⟫ := rfl
  have hXn : P.X ≠ 0 := hX.ne'
  have hun : P.u ≠ 0 := hu.ne'
  have c0 : T24.SF.cB 0 = 1 := by decide
  have c1 : T24.SF.cB 1 = 2 := by decide
  have c2 : T24.SF.cB 2 = 5 := by decide
  have c3 : T24.SF.cB 3 = 3 := by decide
  have c4 : T24.SF.cB 4 = 4 := by decide
  have c5 : T24.SF.cB 5 = 6 := by decide
  have a12 : (1 + 1 : ZMod 6) = 2 := by decide
  have a23 : (2 + 1 : ZMod 6) = 3 := by decide
  have a34 : (3 + 1 : ZMod 6) = 4 := by decide
  have a45 : (4 + 1 : ZMod 6) = 5 := by decide
  have a50 : (5 + 1 : ZMod 6) = 0 := by decide
  have b05 : (0 - 1 : ZMod 6) = 5 := by decide
  have b21 : (2 - 1 : ZMod 6) = 1 := by decide
  have b32 : (3 - 1 : ZMod 6) = 2 := by decide
  have b43 : (4 - 1 : ZMod 6) = 3 := by decide
  have b54 : (5 - 1 : ZMod 6) = 4 := by decide
  have hl : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  -- the quad identity in the form used by rows 53, 34
  have iq := P.idq hXn (hV.ne') hJ.ne'
  have i25 := P.id25 hXn hun hf.ne'
  have i46 := P.id46 hXn hun hK.ne'
  have i61 := P.id61 hXn hun
  refine ⟨-(h * P.Dl / det24 x), T, ?_, ?_⟩
  · intro i hi
    rcases hl i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · -- edge 2 → 5 at x 2: `T < E`
      rw [a12, c1, c2, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r5 r2) r2 rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := 0) (by simp only [In.ip]; ring) ?_
      have e1 : (P.d - 0) * (P.f - 0) - (P.f - 0) * (P.d - 1) = P.f := by ring
      have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) 0 1 0 = P.E := by
        simp only [In.E, In.z, In.ip, In.u]; ring
      rw [e1, e2]; exact mul_pos hf (by linarith)
    · -- edge 5 → 3 at x 5: `T < z5 + h P5`
      rw [a23, c2, c3, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r3 r5) (diff_rep r5 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.P5) ?_ ?_
      · have := iq P.d P.e P.f
        simp only [In.Mf, In.P5, In.V, In.u, In.D] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination s * this
      · have e1 : (1 + s * (P.a - 1) + t * (P.d - 1) - P.d) * (P.f - 0) -
            (s * P.c + t * P.f - P.f) * (P.d - 1) = s * P.V := by simp only [In.V, In.u, In.D]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (P.d - 0) (P.e - 0) (P.f - 0) = P.z5 := by
          simp only [In.z5, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos (mul_pos hs hV) (by linarith)
    · -- edge 3 → 4 at x 3: `T < z3 + h P3`
      rw [a34, c3, c4, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r4 r3) (diff_rep r3 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.P3) ?_ ?_
      · have := iq (1 + s * (P.a - 1) + t * (P.d - 1)) (s * P.b + t * P.e) (s * P.c + t * P.f)
        simp only [In.P3, hp, hr]
        simp only [In.Mf, In.V, In.u, In.D] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination (1 - s) * this
      · have e1 : (P.a - (1 + s * (P.a - 1) + t * (P.d - 1))) * (P.f - 0) -
            (P.c - (s * P.c + t * P.f)) * (P.d - 1) = (1 - s) * P.V := by simp only [In.V, In.u, In.D]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (1 + s * (P.a - 1) + t * (P.d - 1) - 0)
            (s * P.b + t * P.e - 0) (s * P.c + t * P.f - 0) = P.z3 := by
          simp only [In.z3, In.z, In.ip, In.u, hp, hq, hr]; ring
        rw [e1, e2]; exact mul_pos (mul_pos (by linarith) hV) (by linarith)
    · -- edge 4 → 6 at x 4: `T > z4 + h L4`
      rw [a45, c4, c5, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r6 r4) (diff_rep r4 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.L4) ?_ ?_
      · have := i46 P.a P.b P.c
        simp only [In.L4, In.W4]
        simp only [In.Mf, In.K46, In.u] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination this
      · have e1 : (0 - P.a) * (P.f - 0) - (1 - P.c) * (P.d - 1) = -P.K46 := by
          simp only [In.K46, In.u]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (P.a - 0) (P.b - 0) (P.c - 0) = P.z4 := by
          simp only [In.z4, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · -- edge 6 → 1 at x 6: `T > B + h m6`
      rw [a50, c5, c0, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r1 r6) r6 rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.m6) ?_ ?_
      · have := i61 0 0 1
        rw [P.idS hXn hun] at this
        simp only [In.Mf, In.u] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination this
      · have e1 : (0 - 0) * (P.f - 0) - (0 - 1) * (P.d - 1) = -P.u := by simp only [In.u]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) 0 0 1 = P.B := by
          simp only [In.B, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · intro i hi
    rcases hl i with rfl | rfl | rfl | rfl | rfl | rfl
    · -- edge 6 → 1 at x 1: `T > 0`
      rw [b05, c0, c5, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r1 r6) r1 rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := 0) (by simp only [In.ip]; ring) ?_
      have e1 : (0 - 0) * (P.f - 0) - (0 - 1) * (P.d - 1) = -P.u := by simp only [In.u]; ring
      have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) 0 0 0 = 0 := by simp only [In.ip]; ring
      rw [e1, e2]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact absurd rfl hi
    · -- edge 2 → 5 at x 5: `T < z5 + h U5`
      rw [b21, c2, c1, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r5 r2) (diff_rep r5 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.U5) ?_ ?_
      · have := i25 P.d P.e P.f
        simp only [In.U5]
        simp only [In.Mf, In.u] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination this
      · have e1 : (P.d - 0) * (P.f - 0) - (P.f - 0) * (P.d - 1) = P.f := by ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (P.d - 0) (P.e - 0) (P.f - 0) = P.z5 := by
          simp only [In.z5, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos hf (by linarith)
    · -- edge 5 → 3 at x 3: `T < z3 + h P3`
      rw [b32, c3, c2, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r3 r5) (diff_rep r3 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.P3) ?_ ?_
      · have := iq (1 + s * (P.a - 1) + t * (P.d - 1)) (s * P.b + t * P.e) (s * P.c + t * P.f)
        simp only [In.P3, hp, hr]
        simp only [In.Mf, In.V, In.u, In.D] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination s * this
      · have e1 : (1 + s * (P.a - 1) + t * (P.d - 1) - P.d) * (P.f - 0) -
            (s * P.c + t * P.f - P.f) * (P.d - 1) = s * P.V := by simp only [In.V, In.u, In.D]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (1 + s * (P.a - 1) + t * (P.d - 1) - 0)
            (s * P.b + t * P.e - 0) (s * P.c + t * P.f - 0) = P.z3 := by
          simp only [In.z3, In.z, In.ip, In.u, hp, hq, hr]; ring
        rw [e1, e2]; exact mul_pos (mul_pos hs hV) (by linarith)
    · -- edge 3 → 4 at x 4: `T < z4 + h P4`
      rw [b43, c4, c3, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r4 r3) (diff_rep r4 r1) rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.P4) ?_ ?_
      · have := iq P.a P.b P.c
        simp only [In.P4]
        simp only [In.Mf, In.V, In.u, In.D] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination (1 - s) * this
      · have e1 : (P.a - (1 + s * (P.a - 1) + t * (P.d - 1))) * (P.f - 0) -
            (P.c - (s * P.c + t * P.f)) * (P.d - 1) = (1 - s) * P.V := by simp only [In.V, In.u, In.D]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) (P.a - 0) (P.b - 0) (P.c - 0) = P.z4 := by
          simp only [In.z4, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos (mul_pos (by linarith) hV) (by linarith)
    · -- edge 4 → 6 at x 6: `T > B + h L6`
      rw [b54, c5, c4, row_coord P E0 E1 E2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gg gX gY gi gj gk
        (diff_rep r6 r4) r6 rw50, ← h24]
      refine rowpos hne hd hDl hX (Q := P.L6) ?_ ?_
      · have := i46 0 0 1
        have hW : P.W 0 1 = P.R0p := by simp only [In.W]; ring
        rw [hW] at this
        simp only [In.L6]
        simp only [In.Mf, In.K46, In.u] at this ⊢
        simp only [In.ip] at this ⊢
        linear_combination this
      · have e1 : (0 - P.a) * (P.f - 0) - (1 - P.c) * (P.d - 1) = -P.K46 := by
          simp only [In.K46, In.u]; ring
        have e2 : P.ip (P.d - 1) (P.e - 0) (P.f - 0) 0 0 1 = P.B := by
          simp only [In.B, In.z, In.ip, In.u]; ring
        rw [e1, e2]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)


/-! ## Automatic identities and signs (A14 secs. 1-2) -/

/-- The scalar facts `SpinCuts.class11` / `cuts` take: `z0 < 0`, `P0 < 0`, the quad decompositions of `z3`, `P3`,
`m6 > 0`, `L6 ≤ m6`, `P4 - L4 = (A0 + C0) W4` with `A0 + C0 > 0`. -/
theorem a14_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd1 : oblX0 x 5 < 1) (hV : 0 < (inp x).V) (hZ : 0 < (inp x).Z) (hK : 0 < (inp x).K46) :
    (inp x).z0 < 0 ∧ (inp x).P0 < 0 ∧
      (inp x).z3 = s * (inp x).z4 + t * (inp x).z5 + (s + t - 1) * (-(inp x).z0) ∧
      (inp x).P3 = s * (inp x).P4 + t * (inp x).P5 + (s + t - 1) * (-(inp x).P0) ∧
      0 < (inp x).m6 ∧ (inp x).L6 ≤ (inp x).m6 ∧
      (inp x).P4 - (inp x).L4 = ((inp x).A0 + (inp x).C0) * (inp x).W4 ∧ 0 < (inp x).A0 + (inp x).C0 := by
  have TT := Minimality.T24.M4.type24OfFac F
  obtain ⟨-, hX, -, hal, hga, hbe, hi, hj, hk⟩ := gram_facts F hO
  set P := inp x with hP
  have hf : 0 < P.f := TT.X6_pos (v := 5) (by decide)
  have he : 0 < P.e := TT.X2_pos (v := 5) (by decide)
  have ha : 0 < P.a := TT.X0_pos (v := 4) (by decide)
  have hb : 0 < P.b := TT.X2_pos (v := 4) (by decide)
  have hJ : 0 < P.J := PinchS2.j_pos F
  have hu : 0 < P.u := by simp only [In.u]; exact sub_pos.2 hd1
  have hXn : P.X ≠ 0 := hX.ne'
  have hun : P.u ≠ 0 := hu.ne'
  obtain ⟨c3a, c3b, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hx3
  have hp : P.p = 1 + s * (P.a - 1) + t * (P.d - 1) := by simp only [hP, inp]; linarith
  have hq : P.q = s * P.b + t * P.e := c3b
  have hr : P.r = s * P.c + t * P.f := c3c
  have hg : 0 < P.g := by
    have : 0 ≤ P.i ^ 2 / P.X := by positivity
    simp only [In.al] at hal; linarith
  have hI : 0 ≤ P.I := by simp only [In.I]; positivity
  have hKk : 0 ≤ P.K := by simp only [In.K]; positivity
  have heu : 0 < P.e / P.u := div_pos he hu
  have hv : 0 < P.v := div_pos hV hJ
  have hlp : 0 < P.l := div_pos hZ hJ
  have hA0 : 0 < P.A0 := div_pos hlp (mul_pos hv hu)
  have hC0 : 0 < P.C0 := div_pos (by linarith [mul_pos ha he, mul_pos hb hu]) (mul_pos hu hK)
  have hd6 : 0 ≤ P.d6 := by
    simp only [In.d6]; linarith [mul_nonneg (add_nonneg heu.le hI) hbe, mul_nonneg hKk hal.le]
  have hL0 : 0 < P.L0 := by simp only [In.L0]; linarith [mul_pos hal hu, mul_nonneg hbe hf.le]
  have hR0p : 0 ≤ P.R0p := by simp only [In.R0p]; linarith [mul_nonneg hbe hu.le, mul_pos hga hf]
  have hm6 : 0 < P.m6 := by
    simp only [In.m6]; linarith [mul_pos (add_pos_of_pos_of_nonneg heu hI) hga, mul_nonneg hKk hbe]
  have psw := P.idPSW hXn hun hV.ne' hJ.ne'
  have hS := P.idS hXn hun
  refine ⟨?_, ?_, ?_, ?_, hm6, ?_, ?_, add_pos hA0 hC0⟩
  · simp only [In.z0, In.z, In.ip]
    linarith [mul_pos hg hu, mul_nonneg hi he.le, mul_nonneg hj hf.le]
  · have e : P.P0 = -P.d6 - P.A0 * P.L0 := by
      simp only [In.P0]; rw [psw, hS]; simp only [In.W]; ring
    rw [e]; linarith [mul_pos hA0 hL0]
  · simp only [In.z3, In.z4, In.z5, In.z0, In.z, In.ip, hp, hq, hr]; ring
  · simp only [In.P3, In.P4, In.P5, In.P0, In.Pq, In.R1, In.R0, In.R2, hp, hr]; ring
  · have e : P.L6 = P.m6 - P.C0 * P.R0p := by simp only [In.L6]; rw [hS]; ring
    rw [e]; linarith [mul_nonneg hC0.le hR0p]
  · simp only [In.P4, In.L4, In.W4]; rw [psw]; ring

/-! ## Corollaries: the hard core with class (11) / the cuts stated on `x` -/

/-- **`pinch_hard_core` with class (11) on `x`.**  Beyond the hard core (`V > 0`, `a ≤ 1`, `r < c`): `Z > 0`
(sel1's mirror `V' > 0`), the edge-46 slope `K46 > 0`, `B = z6 > 0`, class (11) `B < z4 < min(E, z5)`, `W4 > 0`. -/
theorem pinch_hard_core_of_11' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hZ : 0 < (inp x).Z) (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B)
    (hBz : (inp x).B < (inp x).z4) (hzE : (inp x).z4 < (inp x).E) (hz5 : (inp x).z4 < (inp x).z5)
    (hW4 : 0 < (inp x).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨hz0, hP0, hz3, hP3, -, -, hPL, hAC⟩ := a14_facts F hO hx3 hd1 hV' hZ hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_of_11 hCR hV ha hrc (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK)
    hB hBz hzE hz5 hL hs ht (by linarith) hz0 hP0 hz3 hP3

/-- **`pinch_hard_core` with the three cuts on `x`** (case `z4 ≤ B`, `m5 = min(P5, U5)`).  Extra inputs as in
`pinch_hard_core_of_11'`, plus `m5 < m6` (A14 (8), not derived here). -/
theorem pinch_hard_core_of_cuts' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (hV : 0 < (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5)
    (ha : oblX0 x 4 ≤ 1) (hrc : oblX6 x 3 < oblX6 x 4)
    (hZ : 0 < (inp x).Z) (hK : 0 < (inp x).K46) (hB : 0 < (inp x).B) (hW4 : 0 < (inp x).W4)
    (hQ : min (inp x).P5 (inp x).U5 < (inp x).m6)
    (hz4 : (inp x).z4 ≤ (inp x).B) (hPg : 0 < (inp x).P4 - (inp x).m6)
    (c2 : (inp x).m6 * ((inp x).B - (inp x).z4) < ((inp x).E - (inp x).B) * ((inp x).P4 - (inp x).m6))
    (c3 : ((inp x).m6 - min (inp x).P5 (inp x).U5) * ((inp x).B - (inp x).z4) <
      ((inp x).z5 - (inp x).B) * ((inp x).P4 - (inp x).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hd1 := PinchS2.d_lt_one_of_V F hV ha
  have hs1 := PinchS2.s_lt_one_of_rc F ht hx3 hrc
  have hV' : 0 < (inp x).V := hV
  obtain ⟨hz0, hP0, hz3, hP3, hm6, hL6, hPL, hAC⟩ := a14_facts F hO hx3 hd1 hV' hZ hK
  have hL : (inp x).L4 < (inp x).P4 := by nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_of_cuts hCR hV ha hrc (spinBridge_a14 F hx3 hs hs1 hd1 hV' hK)
    hB hm6 hL6 hL hQ (min_le_left _ _) (min_le_right _ _) hs ht (by linarith) hz0 hP0 hz3 hP3 hz4 hPg c2 c3

/-! ## Mirror orientation (`x ∘ pi24`; quad coefficient of the mirrored `x 4` is `t`) -/

theorem ob1_mir {x : Fin 7 → ℝ³} (hO : Minimality.H24K.SAT.OB1 x) :
    Minimality.H24K.SAT.OB1 (x ∘ Minimality.T24.Sym.pi24) := by
  obtain ⟨o1, o2, o3⟩ := hO
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Function.comp, Minimality.T24.Sym.pi24, Equiv.coe_fn_mk] <;>
    simp only [Matrix.cons_val, real_inner_comm] <;> first | exact o1 | exact o2 | exact o3

theorem pinch_hard_core_mir_of_11' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hZ : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).Z) (hK : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).K46)
    (hB : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).B)
    (hBz : (inp (x ∘ Minimality.T24.Sym.pi24)).B < (inp (x ∘ Minimality.T24.Sym.pi24)).z4)
    (hzE : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 < (inp (x ∘ Minimality.T24.Sym.pi24)).E)
    (hz5 : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 < (inp (x ∘ Minimality.T24.Sym.pi24)).z5)
    (hW4 : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).W4) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).V := hV
  obtain ⟨hz0, hP0, hz3, hP3, -, -, hPL, hAC⟩ := a14_facts G (ob1_mir hO) hx3' hd1 hV' hZ hK
  have hL : (inp (x ∘ Minimality.T24.Sym.pi24)).L4 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 := by
    nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_mir_of_11 hCR G hV ha hrc (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK)
    hB hBz hzE hz5 hL ht hs (by linarith) hz0 hP0 hz3 hP3

theorem pinch_hard_core_mir_of_cuts' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24))
    (hV : 0 < (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 5) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 -
      (1 - oblX0 (x ∘ Minimality.T24.Sym.pi24) 4) * oblX6 (x ∘ Minimality.T24.Sym.pi24) 5)
    (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 ≤ 1)
    (hrc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 < oblX6 (x ∘ Minimality.T24.Sym.pi24) 4)
    (hZ : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).Z) (hK : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).K46)
    (hB : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).B) (hW4 : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).W4)
    (hQ : min (inp (x ∘ Minimality.T24.Sym.pi24)).P5 (inp (x ∘ Minimality.T24.Sym.pi24)).U5 <
      (inp (x ∘ Minimality.T24.Sym.pi24)).m6)
    (hz4 : (inp (x ∘ Minimality.T24.Sym.pi24)).z4 ≤ (inp (x ∘ Minimality.T24.Sym.pi24)).B)
    (hPg : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6)
    (c2 : (inp (x ∘ Minimality.T24.Sym.pi24)).m6 *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).B - (inp (x ∘ Minimality.T24.Sym.pi24)).z4) <
      ((inp (x ∘ Minimality.T24.Sym.pi24)).E - (inp (x ∘ Minimality.T24.Sym.pi24)).B) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6))
    (c3 : ((inp (x ∘ Minimality.T24.Sym.pi24)).m6 -
        min (inp (x ∘ Minimality.T24.Sym.pi24)).P5 (inp (x ∘ Minimality.T24.Sym.pi24)).U5) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).B - (inp (x ∘ Minimality.T24.Sym.pi24)).z4) <
      ((inp (x ∘ Minimality.T24.Sym.pi24)).z5 - (inp (x ∘ Minimality.T24.Sym.pi24)).B) *
        ((inp (x ∘ Minimality.T24.Sym.pi24)).P4 - (inp (x ∘ Minimality.T24.Sym.pi24)).m6)) : False := by
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := id hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  have hd1 := PinchS2.d_lt_one_of_V G hV ha
  have ht1 := PinchS2.s_lt_one_of_rc G hs hx3' hrc
  have hV' : 0 < (inp (x ∘ Minimality.T24.Sym.pi24)).V := hV
  obtain ⟨hz0, hP0, hz3, hP3, hm6, hL6, hPL, hAC⟩ := a14_facts G (ob1_mir hO) hx3' hd1 hV' hZ hK
  have hL : (inp (x ∘ Minimality.T24.Sym.pi24)).L4 < (inp (x ∘ Minimality.T24.Sym.pi24)).P4 := by
    nlinarith [mul_pos hAC hW4]
  exact pinch_hard_core_mir_of_cuts hCR G hV ha hrc (spinBridge_a14 G hx3' ht ht1 hd1 hV' hK)
    hB hm6 hL6 hL hQ (min_le_left _ _) (min_le_right _ _) ht hs (by linarith) hz0 hP0 hz3 hP3 hz4 hPg c2 c3

/-! ## Satisfiability instances (pure lemmas) -/

/-- The Test C shape of A14 sec. 3 with the diagonal metric `(1, 2, 1)`: all nonzero hypotheses of the pure
identities hold. -/
noncomputable def exIn : In :=
  ⟨1 - (90 / 127) / 64 - 31 * (465 / 508) / 128, 15 / 16, 15 / 16, 63 / 64, 1 / 32, 1, 97 / 128, 1, 1 / 4,
    1, 2, 1, 0, 0, 0⟩

example : exIn.X ≠ 0 ∧ exIn.u ≠ 0 ∧ exIn.f ≠ 0 ∧ exIn.V ≠ 0 ∧ exIn.J ≠ 0 ∧ exIn.K46 ≠ 0 := by
  simp only [exIn, In.u, In.V, In.J, In.D, In.K46]; norm_num

example : True := by
  have := rowpos (δ := 1) (Dl := 1) (X := 1) (κ := 1) (zz := 1) (M := 0) (Q := 0) (h := 1) (T := 0)
    one_ne_zero (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
  trivial

end Minimality.SpinBridgeA14
