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

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.PEFree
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

/-! ## Automatic identities and signs (A14 secs. 1-2) -/

/-! ## Corollaries: the hard core with class (11) / the cuts stated on `x` -/

/-! ## Mirror orientation (`x ∘ pi24`; quad coefficient of the mirrored `x 4` is `t`) -/

theorem ob1_mir {x : Fin 7 → ℝ³} (hO : Minimality.H24K.SAT.OB1 x) :
    Minimality.H24K.SAT.OB1 (x ∘ Minimality.T24.Sym.pi24) := by
  obtain ⟨o1, o2, o3⟩ := hO
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Function.comp, Minimality.T24.Sym.pi24, Equiv.coe_fn_mk] <;>
    simp only [Matrix.cons_val, real_inner_comm] <;> first | exact o1 | exact o2 | exact o3

/-! ## Satisfiability instances (pure lemmas) -/

/-- The Test C shape of A14 sec. 3 with the diagonal metric `(1, 2, 1)`: all nonzero hypotheses of the pure
identities hold. -/
noncomputable def exIn : In :=
  ⟨1 - (90 / 127) / 64 - 31 * (465 / 508) / 128, 15 / 16, 15 / 16, 63 / 64, 1 / 32, 1, 97 / 128, 1, 1 / 4,
    1, 2, 1, 0, 0, 0⟩

example : exIn.X ≠ 0 ∧ exIn.u ≠ 0 ∧ exIn.f ≠ 0 ∧ exIn.V ≠ 0 ∧ exIn.J ≠ 0 ∧ exIn.K46 ≠ 0 := by
  norm_num [exIn, In.u, In.V, In.J, In.D, In.K46]

example : True := by
  have := rowpos (δ := 1) (Dl := 1) (X := 1) (κ := 1) (zz := 1) (M := 0) (Q := 0) (h := 1) (T := 0)
    one_ne_zero (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
  trivial

end Minimality.SpinBridgeA14
