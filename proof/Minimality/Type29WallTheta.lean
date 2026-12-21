module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185

/-!
# Type 29: Theta-wall on `k < 1` (`WallThetaN`, Astra `A196` §1b, `HT500a`)

With unprojected vectors `B = (s - 1) X + E Y` and `P = Z - X` (scaled by `YY = Y.Y > 0`):
- `N = B.B / YY`, `D = B.P / YY`, `L = P.P / YY`, `x_ = B.Y / YY`, `w = P.Y / YY`

Three linear bounds on the same squared length `N` (under `k < 1`, `b ≤ a t`, `R > 1`, `J > 0`):
- `(3)` moving row (`A.X ≤ 0`):          `N ≥ m D - m E w + I x_ + K`
- `(4)` far + `(O - A).P`:                `N ≤ β D + γ w`
- `(5)` obtuse corner `(X - Q).(Y - Q)`:  `N ≤ (p - J) x_ + p J`

For any `θ ∈ [0, 1]`, taking `(1 - θ) · (4) + θ · (5) - (3)` and using `D ≥ p w`
(`WallGN.CP_nonpos`) yields
`(6)` `d_θ ≥ 0 → W_θ w + X_θ x_ + K_θ ≤ 0`,
contradicting `x_ > 0`, `w > 0`, `x_ + J ≤ w ≤ R x_` under the two-branch closing
comparisons (which strictly generalize `(7)`).

State `WallThetaN` with `θ ∈ [0, 1]` universally quantified (per `HT500a` addendum).
No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallTheta

/-! ## Scalar definitions (`A196` §1a–§1b) -/

def g_of (c k : ℝ) : ℝ := 1 + c - k
noncomputable def eps_of (s : ℝ) : ℝ := 1 / (s - 1)
noncomputable def lam_of (s : ℝ) : ℝ := 1 + eps_of s
noncomputable def u_of (c k s : ℝ) : ℝ := g_of c k * eps_of s
noncomputable def C_of (c k s : ℝ) : ℝ := (c - k) * eps_of s
noncomputable def r_of (a h s : ℝ) : ℝ := (a - h) * eps_of s
noncomputable def R_of (a h s : ℝ) : ℝ := r_of a h s / h
noncomputable def E_of (c e k s : ℝ) : ℝ := e / u_of c k s
noncomputable def f_of (c e k : ℝ) : ℝ := e / g_of c k
noncomputable def J_of (c e k s t : ℝ) : ℝ := t - E_of c e k s
noncomputable def p_of (c e k s t : ℝ) : ℝ := (1 + f_of c e k - J_of c e k s t) / lam_of s

noncomputable def m_of (c k s : ℝ) : ℝ := k / C_of c k s
noncomputable def I_of (c e k s : ℝ) : ℝ := E_of c e k s * (C_of c k s - eps_of s) / C_of c k s
noncomputable def K_of (c e k s : ℝ) : ℝ := E_of c e k s * f_of c e k / C_of c k s

noncomputable def beta_of (a h c k s : ℝ) : ℝ :=
  (2 * k - 1) / u_of c k s +
    k * (1 - k) * (C_of c k s - r_of a h s) / ((k - h) * u_of c k s ^ 2)

noncomputable def gamma_of (a b h c e k s : ℝ) : ℝ :=
  k * (1 - k) * (b + r_of a h s * E_of c e k s + f_of c e k) / ((k - h) * u_of c k s ^ 2)

noncomputable def d_of (a h c k s θ : ℝ) : ℝ :=
  m_of c k s - (1 - θ) * beta_of a h c k s

noncomputable def W_of (a b h c e k s t θ : ℝ) : ℝ :=
  p_of c e k s t * d_of a h c k s θ -
    m_of c k s * E_of c e k s - (1 - θ) * gamma_of a b h c e k s

noncomputable def X_of (c e k s t θ : ℝ) : ℝ :=
  I_of c e k s - θ * (p_of c e k s t - J_of c e k s t)

noncomputable def Kth_of (c e k s t θ : ℝ) : ℝ :=
  K_of c e k s - θ * p_of c e k s t * J_of c e k s t

/-- The two-branch closing condition from `A196` §1b (strictly generalizes `(7)`). -/
def CloseCond (a b h c e k s t θ : ℝ) : Prop :=
  let R := R_of a h s
  let J := J_of c e k s t
  let W := W_of a b h c e k s t θ
  let X := X_of c e k s t θ
  let Kth := Kth_of c e k s t θ
  0 ≤ d_of a h c k s θ ∧
  ((0 ≤ W ∧ 0 ≤ W + X ∧ 0 < Kth + J * W) ∨
   (W < 0 ∧ 0 ≤ R * W + X ∧ 0 < Kth))

/-- The scalar contradiction (`A196` §1b `(6)–(7)` + two-branch refinement). -/
theorem theta_scalar {a b h c e k s t θ N D L x_ w : ℝ}
    (hs1 : 1 < s) (hh : 0 < h) (hk : 0 < k) (hhk : h < k) (hk1 : k < 1)
    (hck : k < c)
    (hR1 : 1 < R_of a h s) (hJ : 0 < J_of c e k s t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hw_lo : x_ + J_of c e k s t ≤ w)
    (hw_hi : w ≤ R_of a h s * x_)
    (hD_ge : p_of c e k s t * w ≤ D)
    (hr3_raw : k * D - C_of c k s * N - E_of c e k s * k * w +
        E_of c e k s * (C_of c k s - eps_of s) * x_ +
        E_of c e k s * f_of c e k ≤ 0)
    (hr_oap : (k - h) * L ≤ (C_of c k s - r_of a h s) * D +
        (b + r_of a h s * E_of c e k s + f_of c e k) * w)
    (hr_far : u_of c k s ^ 2 * N ≤ (2 * k - 1) * u_of c k s * D + k * (1 - k) * L)
    (hr5 : N ≤ (p_of c e k s t - J_of c e k s t) * x_ +
        p_of c e k s t * J_of c e k s t)
    (hclose : CloseCond a b h c e k s t θ) : False := by
  set ε := eps_of s
  set g := g_of c k
  set u := u_of c k s
  set C := C_of c k s
  set r := r_of a h s
  set R := R_of a h s
  set E := E_of c e k s
  set f := f_of c e k
  set J := J_of c e k s t
  set p := p_of c e k s t
  set m := m_of c k s
  set I := I_of c e k s
  set K := K_of c e k s
  set β := beta_of a h c k s
  set γ := gamma_of a b h c e k s
  set d := d_of a h c k s θ
  set W := W_of a b h c e k s t θ
  set X := X_of c e k s t θ
  set Kth := Kth_of c e k s t θ
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hε_pos : 0 < ε := by dsimp only [ε, eps_of]; positivity
  have hg_pos : 0 < g := by dsimp only [g, g_of]; linarith only [hck]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hC_pos : 0 < C := mul_pos (by linarith only [hck]) hε_pos
  have hkh_pos : 0 < k - h := by linarith only [hhk]
  have hn_pos : 0 < 1 - k := by linarith only [hk1]
  -- (2) x_ > 0, w > 0 from x_ + J ≤ w ≤ R * x_
  have hx_pos : 0 < x_ := by nlinarith only [hw_lo, hw_hi, hJ, hR1]
  have hw_pos : 0 < w := by linarith only [hw_lo, hx_pos, hJ]
  -- (3) N ≥ m * D - m * E * w + I * x_ + K
  have h3 : m * D - m * E * w + I * x_ + K ≤ N := by
    have hmul : C * (m * D - m * E * w + I * x_ + K) ≤ C * N := by
      have heq : C * (m * D - m * E * w + I * x_ + K) =
          k * D - E * k * w + E * (C - ε) * x_ + E * f := by
        dsimp only [m, I, K, m_of, I_of, K_of]
        change C * (k / C * D - k / C * E * w + E * (C - ε) / C * x_ + E * f / C) = _
        field_simp [hC_pos.ne']
      rw [heq]
      linarith only [hr3_raw]
    exact le_of_mul_le_mul_left hmul hC_pos
  -- (4) N ≤ β * D + γ * w
  have h4 : N ≤ β * D + γ * w := by
    have hkn_pos : 0 < k * (1 - k) := mul_pos hk hn_pos
    have hcomb : (k - h) * u ^ 2 * N ≤
        (k - h) * (2 * k - 1) * u * D +
        k * (1 - k) * ((C - r) * D + (b + r * E + f) * w) := by
      have h1 := mul_le_mul_of_nonneg_left hr_far hkh_pos.le
      have h2 := mul_le_mul_of_nonneg_left hr_oap hkn_pos.le
      linarith only [h1, h2]
    have hdenom_pos : 0 < (k - h) * u ^ 2 := by positivity
    have hmul : (k - h) * u ^ 2 * N ≤ (k - h) * u ^ 2 * (β * D + γ * w) := by
      have heq : (k - h) * u ^ 2 * (β * D + γ * w) =
          (k - h) * (2 * k - 1) * u * D +
          k * (1 - k) * ((C - r) * D + (b + r * E + f) * w) := by
        dsimp only [β, γ, beta_of, gamma_of]
        change (k - h) * u ^ 2 * (((2 * k - 1) / u + k * (1 - k) * (C - r) / ((k - h) * u ^ 2)) * D +
          k * (1 - k) * (b + r * E + f) / ((k - h) * u ^ 2) * w) = _
        field_simp [hu_pos.ne', hkh_pos.ne']
        ring
      rw [heq]
      exact hcomb
    exact le_of_mul_le_mul_left hmul hdenom_pos
  -- (6) d ≥ 0 → W * w + X * x_ + Kth ≤ 0
  rcases hclose with ⟨hd_nn, hbr⟩
  have h1θ : 0 ≤ 1 - θ := by linarith only [hθ1]
  have h6 : W * w + X * x_ + Kth ≤ 0 := by
    have h4w := mul_le_mul_of_nonneg_left h4 h1θ
    have h5w := mul_le_mul_of_nonneg_left hr5 hθ0
    have hdw := mul_le_mul_of_nonneg_left hD_ge hd_nn
    have hsum : d * D - m * E * w - (1 - θ) * γ * w + X * x_ + Kth ≤ 0 := by
      have : d * D - m * E * w - (1 - θ) * γ * w + X * x_ + Kth =
          (m * D - m * E * w + I * x_ + K) -
            ((1 - θ) * (β * D + γ * w) + θ * ((p - J) * x_ + p * J)) := by
        dsimp only [d, X, Kth, d_of, X_of, Kth_of]
        ring
      rw [this]
      linarith only [h3, h4w, h5w]
    have hWeq : W * w = p * d * w - m * E * w - (1 - θ) * γ * w := by
      dsimp only [W, W_of]; ring
    linarith only [hsum, hdw, hWeq]
  -- Two-branch contradiction
  rcases hbr with ⟨hW_nn, hWX, hKJ⟩ | ⟨hW_neg, hRWX, hK_pos⟩
  · have hstep : (W + X) * x_ + (Kth + J * W) ≤ W * w + X * x_ + Kth := by
      nlinarith only [hW_nn, hw_lo]
    have hpos : 0 < (W + X) * x_ + (Kth + J * W) := by
      have : 0 ≤ (W + X) * x_ := mul_nonneg hWX hx_pos.le
      linarith only [this, hKJ]
    linarith only [h6, hstep, hpos]
  · have hstep : (R * W + X) * x_ + Kth ≤ W * w + X * x_ + Kth := by
      nlinarith only [hW_neg, hw_hi]
    have hpos : 0 < (R * W + X) * x_ + Kth := by
      have : 0 ≤ (R * W + X) * x_ := mul_nonneg hRWX hx_pos.le
      linarith only [this, hK_pos]
    linarith only [h6, hstep, hpos]

/-! ## `N`-level theorem `WallThetaN` / `wallTheta_of` -/

def WallThetaN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
  N.h2 < -N.a2 →
  N.b0 ≤ -N.a0 * N.t →
  1 < R_of (-N.a0) N.h0 N.s →
  0 < J_of (-N.a2) (-N.b2) N.h2 N.s N.t →
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    ¬ CloseCond (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t θ

set_option maxHeartbeats 1200000 in
/-- **`wallTheta_of`**: proves `WallThetaN` from `CoreRowsN`, root walls (`hMH`, `hA`, `hOS`),
`WallGN.CP_nonpos`, and `OB6.2.2`. -/
theorem wallTheta_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N) :
    WallThetaN N := by
  intro hs1 hq hJ htcse hm1ne hk1 hck hbat hR1 hJ_pos θ hθ0 hθ1 hclose
  -- Letters and chamber convexity
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs1.le (by linarith only [hq]) hhk
    linarith [this, mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs1.le hq hJ
    linarith [this]
  have hCP_raw : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB LtN H hs1 ht hhk hha hHM hordS
  have hh_pos : 0 < h := H.hh
  have hk_pos : 0 < k := H.hk
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hε_pos : 0 < eps_of s := by dsimp only [eps_of]; positivity
  have hg_pos : 0 < g_of c k := by dsimp only [g_of]; linarith only [hck]
  have hu_pos : 0 < u_of c k s := mul_pos hg_pos hε_pos
  have hf_eq_εE : f_of c e k = eps_of s * E_of c e k s := by
    dsimp only [f_of, E_of, u_of]
    field_simp [hg_pos.ne', hε_pos.ne']
  -- Frame vectors X, Y, Z and coordinates of x 0..6
  set X : ℝ³ := x 4 - x 1
  set Y : ℝ³ := x 5 - x 1
  set Z : ℝ³ := x 3 - x 1
  have hYY_pos : 0 < ⟪Y, Y⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪Y, Y⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set ε := eps_of s
  set g := g_of c k
  set u := u_of c k s
  set C := C_of c k s
  set r := r_of a h s
  set R := R_of a h s
  set E := E_of c e k s
  set f := f_of c e k
  set J := J_of c e k s t
  set p := p_of c e k s t
  -- Basic coordinates in X, Y, Z
  have hx0 : x 0 - x 1 = -a • X + b • Y + h • Z := by
    dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hx2 : x 2 - x 1 = -c • X - e • Y + k • Z := by
    dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hx6 : x 6 - x 1 = s • X + t • Y := by
    dsimp only [X, Y]; rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  -- Unprojected vectors B = (s - 1) X + E Y, P = Z - X
  set B : ℝ³ := (s - 1) • X + E • Y
  set P : ℝ³ := Z - X
  set N_ := ⟪B, B⟫ / YY
  set D_ := ⟪B, P⟫ / YY
  set L_ := ⟪P, P⟫ / YY
  set x_ := ⟪B, Y⟫ / YY
  set w_ := ⟪P, Y⟫ / YY
  -- Check vector identities
  have hX_eq : X = ε • B - f • Y := by
    dsimp only [B, ε, eps_of, f, f_of, E, E_of, u_of, g_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs1_pos.ne', hg_pos.ne']
    ring
  have hA_eq : x 2 - x 1 = k • P - C • B - f • Y := by
    rw [hx2]
    dsimp only [P, B, C, C_of, f, f_of, E, E_of, u_of, g_of, ε, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hgn : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [hs1_pos.ne', hgn]
    ring
  have hO_eq : x 0 - x 1 = h • P - r • B + (b + r * E) • Y := by
    rw [hx0]
    dsimp only [P, B, r, r_of, ε, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs1_pos.ne']
    ring
  have hQ_eq : x 6 - x 1 = X + B + J • Y := by
    rw [hx6]
    dsimp only [B, J, J_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hXQ : x 4 - x 6 = -B - J • Y := by
    have : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
    rw [this, hQ_eq]; module
  have hYQ : x 5 - x 6 = lam_of s • (p • Y - B) := by
    have : x 5 - x 6 = Y - (x 6 - x 1) := by dsimp only [Y]; module
    rw [this, hQ_eq, hX_eq]
    dsimp only [p, p_of, lam_of, ε, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hlam_ne : 1 + 1 / (s - 1) ≠ 0 := by positivity
    dsimp only [f, J]
    field_simp [hs1_pos.ne', hlam_ne]
    ring
  have hAX : x 2 - x 4 = k • P - u • B := by
    have : x 2 - x 4 = (x 2 - x 1) - X := by dsimp only [X]; module
    rw [this, hx2]
    dsimp only [P, B, u, u_of, E, E_of, g, g_of, ε, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hgn : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [hs1_pos.ne', hgn]
    ring
  have hAZ : x 2 - x 3 = -(1 - k) • P - u • B := by
    have : x 2 - x 3 = (x 2 - x 1) - Z := by dsimp only [Z]; module
    rw [this, hx2]
    dsimp only [P, B, u, u_of, E, E_of, g, g_of, ε, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hgn : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [hs1_pos.ne', hgn]
    ring
  have hZQ : x 3 - x 6 = P - B - J • Y := by
    have : x 3 - x 6 = Z - (x 6 - x 1) := by dsimp only [Z]; module
    rw [this, hQ_eq]; dsimp only [P]; module
  -- Extract CoreRowsN
  rcases hCR hs1 hq hJ htcse hm1ne with
    ⟨hYT_raw, hUY_raw, _hEP_raw, hOAP_raw, hAXn_raw, _hAXp_raw,
     _hAC_raw, _hW18_raw, _hDQ_raw, _hUB_raw, _hZV_raw, hv_raw, hflt_raw, _hfge_raw⟩
  -- Row w ≤ R x_ from hYT_raw
  have hw_hi : w_ ≤ R * x_ := by
    have hT_eq : TT x a h c e k = (h * g) • (P - R • B) := by
      unfold TT; dsimp only [P, B, R, R_of, r_of, E, E_of, u_of, g, g_of, ε, eps_of, X, Y, Z]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hgn : 1 + c - k ≠ 0 := by linarith only [hck]
      field_simp [hs1_pos.ne', hh_pos.ne', hgn]
      ring
    rw [hT_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right] at hYT_raw
    have hhg_pos : 0 < h * g := mul_pos hh_pos hg_pos
    have h1' : ⟪Y, P⟫ - R * ⟪Y, B⟫ ≤ 0 := by nlinarith only [hYT_raw, hhg_pos]
    rw [real_inner_comm P Y, real_inner_comm B Y] at h1'
    dsimp only [w_, x_]
    rw [div_le_iff₀ hYY_pos]
    calc ⟪P, Y⟫ ≤ R * ⟪B, Y⟫ := by linarith only [h1']
      _ = R * (⟪B, Y⟫ / YY) * YY := by field_simp [hYY_ne]
  -- Row x_ + J ≤ w_ from hUY_raw
  have hw_lo : x_ + J ≤ w_ := by
    rw [hZQ, inner_sub_left, inner_sub_left, real_inner_smul_left] at hUY_raw
    have h0 : 0 ≤ ⟪P, Y⟫ - ⟪B, Y⟫ - J * YY := hUY_raw
    rw [← sub_nonneg]
    have heq : w_ - (x_ + J) = (⟪P, Y⟫ - ⟪B, Y⟫ - J * YY) / YY := by
      dsimp only [w_, x_]; field_simp [hYY_ne]; ring
    rw [heq]; exact div_nonneg h0 hYY_pos.le
  -- Row ν ≤ 0 from hv_raw and b ≤ a * t
  have hnu_le : ⟪X, Y⟫ ≤ 0 := by
    have hUY_nn : 0 ≤ ⟪Z, Y⟫ - ⟪x 6 - x 1, Y⟫ := by
      have : x 3 - x 6 = Z - (x 6 - x 1) := by dsimp only [Z]; module
      rw [this, inner_sub_left] at hUY_raw; exact hUY_raw
    rw [hx6, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hUY_nn
    have ha_pos : 0 < a := by linarith only [hha, hh_pos]
    have h1' : s * ⟪X, Y⟫ + t * YY ≤ ⟪Z, Y⟫ := by linarith only [hUY_nn]
    have h2' : a * ⟪Z, Y⟫ ≤ b * YY := hv_raw
    have h3' : b * YY ≤ a * t * YY := mul_le_mul_of_nonneg_right hbat hYY_pos.le
    have h4' : a * s * ⟪X, Y⟫ ≤ 0 := by nlinarith only [h1', h2', h3', ha_pos]
    have has_pos : 0 < a * s := mul_pos ha_pos (by linarith only [hs1])
    nlinarith only [h4', has_pos]
  -- Row (3) from hAXn_raw
  have hr3_raw : k * D_ - C * N_ - E * k * w_ + E * (C - ε) * x_ + E * f ≤ 0 := by
    have hax : ⟪x 2 - x 1, X⟫ ≤ 0 := hAXn_raw hnu_le
    rw [hA_eq, hX_eq] at hax
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hax
    have hPB : ⟪P, B⟫ = ⟪B, P⟫ := real_inner_comm B P
    have hYB : ⟪Y, B⟫ = ⟪B, Y⟫ := real_inner_comm B Y
    rw [hPB, hYB] at hax
    have h1' : ε * (k * ⟪B, P⟫ - C * ⟪B, B⟫ - E * k * ⟪P, Y⟫ +
        E * (C - ε) * ⟪B, Y⟫ + E * f * YY) ≤ 0 := by
      have hfE : f = ε * E := hf_eq_εE
      have heq : ε * (k * ⟪B, P⟫ - C * ⟪B, B⟫ - E * k * ⟪P, Y⟫ +
          E * (C - ε) * ⟪B, Y⟫ + E * f * YY) =
          ε * (k * ⟪B, P⟫) - ε * (C * ⟪B, B⟫) - ε * (f * ⟪B, Y⟫) -
          (f * (k * ⟪P, Y⟫) - f * (C * ⟪B, Y⟫) - f * (f * YY)) := by
        rw [hfE]; ring
      rw [heq]; exact hax
    have h2' : k * ⟪B, P⟫ - C * ⟪B, B⟫ - E * k * ⟪P, Y⟫ +
        E * (C - ε) * ⟪B, Y⟫ + E * f * YY ≤ 0 := by nlinarith only [h1', hε_pos]
    have hdiv : (k * ⟪B, P⟫ - C * ⟪B, B⟫ - E * k * ⟪P, Y⟫ +
        E * (C - ε) * ⟪B, Y⟫ + E * f * YY) / YY ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h2' hYY_pos.le
    have hsimp : (k * ⟪B, P⟫ - C * ⟪B, B⟫ - E * k * ⟪P, Y⟫ +
        E * (C - ε) * ⟪B, Y⟫ + E * f * YY) / YY =
        k * D_ - C * N_ - E * k * w_ + E * (C - ε) * x_ + E * f := by
      dsimp only [D_, N_, w_, x_]; field_simp [hYY_ne]
    rwa [hsimp] at hdiv
  -- Row (O - A).P ≥ 0 from hOAP_raw
  have hr_oap : (k - h) * L_ ≤ (C - r) * D_ + (b + r * E + f) * w_ := by
    have hOA : x 0 - x 2 = (h - k) • P + (C - r) • B + (b + r * E + f) • Y := by
      have : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by module
      rw [this, hO_eq, hA_eq]; module
    rw [hOA] at hOAP_raw
    have hP_eq : x 3 - x 4 = P := by dsimp only [P, Z, X]; module
    rw [hP_eq] at hOAP_raw
    simp only [inner_add_left, real_inner_smul_left] at hOAP_raw
    have hYP : ⟪Y, P⟫ = ⟪P, Y⟫ := real_inner_comm P Y
    rw [hYP] at hOAP_raw
    have h1' : (k - h) * ⟪P, P⟫ ≤ (C - r) * ⟪B, P⟫ + (b + r * E + f) * ⟪P, Y⟫ := by
      linarith only [hOAP_raw]
    have hdiv := div_le_div_of_nonneg_right h1' hYY_pos.le
    have hsimp_l : (k - h) * ⟪P, P⟫ / YY = (k - h) * L_ := by dsimp only [L_]; ring
    have hsimp_r : ((C - r) * ⟪B, P⟫ + (b + r * E + f) * ⟪P, Y⟫) / YY =
        (C - r) * D_ + (b + r * E + f) * w_ := by dsimp only [D_, w_]; field_simp [hYY_ne]
    rwa [hsimp_l, hsimp_r] at hdiv
  -- Row (A - X).(A - Z) ≤ 0 from hflt_raw
  have hr_far : u ^ 2 * N_ ≤ (2 * k - 1) * u * D_ + k * (1 - k) * L_ := by
    have hf := hflt_raw hk1
    rw [hAX, hAZ] at hf
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hf
    have hPB : ⟪P, B⟫ = ⟪B, P⟫ := real_inner_comm B P
    rw [hPB] at hf
    have h1' : u ^ 2 * ⟪B, B⟫ ≤ (2 * k - 1) * u * ⟪B, P⟫ + k * (1 - k) * ⟪P, P⟫ := by
      linarith only [hf]
    have hdiv := div_le_div_of_nonneg_right h1' hYY_pos.le
    have hsimp_l : u ^ 2 * ⟪B, B⟫ / YY = u ^ 2 * N_ := by dsimp only [N_]; ring
    have hsimp_r : ((2 * k - 1) * u * ⟪B, P⟫ + k * (1 - k) * ⟪P, P⟫) / YY =
        (2 * k - 1) * u * D_ + k * (1 - k) * L_ := by dsimp only [D_, L_]; field_simp [hYY_ne]
    rwa [hsimp_l, hsimp_r] at hdiv
  -- Row (5) (X - Q).(Y - Q) ≤ 0 from hD.hOB.2.2
  have hr5 : N_ ≤ (p - J) * x_ + p * J := by
    have hob : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
    rw [hXQ, hYQ, real_inner_smul_right] at hob
    have hlam_pos : 0 < lam_of s := by dsimp only [lam_of]; linarith only [hε_pos]
    have h1' : ⟪-B - J • Y, p • Y - B⟫ ≤ 0 := by nlinarith only [hob, hlam_pos]
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right] at h1'
    have hYB : ⟪Y, B⟫ = ⟪B, Y⟫ := real_inner_comm B Y
    rw [hYB] at h1'
    have h2' : ⟪B, B⟫ ≤ (p - J) * ⟪B, Y⟫ + p * J * YY := by linarith only [h1']
    have hdiv := div_le_div_of_nonneg_right h2' hYY_pos.le
    have hsimp_r : ((p - J) * ⟪B, Y⟫ + p * J * YY) / YY = (p - J) * x_ + p * J := by
      dsimp only [x_]; field_simp [hYY_ne]
    rwa [hsimp_r] at hdiv
  -- Row (Y - Q).P ≤ 0 from hCP_raw
  have hD_ge : p * w_ ≤ D_ := by
    rw [hYQ] at hCP_raw
    have hP_eq : x 3 - x 4 = P := by dsimp only [P, Z, X]; module
    rw [hP_eq, real_inner_smul_left] at hCP_raw
    have hlam_pos : 0 < lam_of s := by dsimp only [lam_of]; linarith only [hε_pos]
    have h1' : ⟪p • Y - B, P⟫ ≤ 0 := by nlinarith only [hCP_raw, hlam_pos]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm P Y] at h1'
    have h2' : p * ⟪P, Y⟫ ≤ ⟪B, P⟫ := by linarith only [h1']
    have hdiv := div_le_div_of_nonneg_right h2' hYY_pos.le
    have hsimp_l : p * ⟪P, Y⟫ / YY = p * w_ := by dsimp only [w_]; ring
    rwa [hsimp_l] at hdiv
  -- Apply theta_scalar
  exact theta_scalar hs1 hh_pos hk_pos hhk hk1 hck hR1 hJ_pos hθ0 hθ1
    hw_lo hw_hi hD_ge hr3_raw hr_oap hr_far hr5 hclose

end Minimality.H29.WallTheta
