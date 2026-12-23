module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185
public import Minimality.Type29.WallBox
public import Minimality.Type29.BranchK1
public import Minimality.NeedleBox

/-!
# Type 29: Parametric needle region `WallNeedleN` (Astra `A191`, `HT492a` retarget)

Formalizes Astra `A191` with NO fitted decimal constants:
`Φ = 1 - K √(1 - 1/(C L₀)) - μ₀ E₀ / ρ₀ > 0`, equivalently the rational
test (18): `1 - A₀ - B₁ > 0 ∧ (1 - A₀ - B₁)² > 4 A₀ B₁`.

Split into three committed steps:
1. Letter definitions, `Guards` (3), and `needle_scalar` (7)–(12).
2. `inner_rect` (14)–(15), `outer_tri` (16)–(17), and `boxApplies_of_needle_gram`.
3. `WallNeedleN` and `wallNeedle_of`.

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallNeedle

/-! ## Letter definitions (`A191` §1–§2) -/

noncomputable def g_of (c k : ℝ) : ℝ := 1 + c - k
noncomputable def f_of (c k : ℝ) : ℝ := 1 / g_of c k
noncomputable def l_of (c k : ℝ) : ℝ := 1 - f_of c k
noncomputable def m_of (a h c k : ℝ) : ℝ := (a - h) / g_of c k
noncomputable def M_of (a h c k : ℝ) : ℝ := m_of a h c k / h
noncomputable def S_of (c k s : ℝ) : ℝ := s / g_of c k
noncomputable def σ_of (c k s : ℝ) : ℝ := S_of c k s - f_of c k
noncomputable def δ_of (a b h c e k : ℝ) : ℝ := 1 - b - m_of a h c k * e
noncomputable def J_of (c e k s t : ℝ) : ℝ := t - σ_of c k s * e

noncomputable def B0_of (a b c e k : ℝ) : ℝ := b / a + e * f_of c k
noncomputable def xm_of (a h c e k s t : ℝ) : ℝ :=
  J_of c e k s t / (M_of a h c k - σ_of c k s)
noncomputable def xp_of (a b c e k s t : ℝ) : ℝ :=
  (B0_of a b c e k - J_of c e k s t) / S_of c k s
noncomputable def wp_of (a b h c e k : ℝ) : ℝ :=
  B0_of a b c e k / (1 + f_of c k / M_of a h c k)

noncomputable def d0_of (a b c k s : ℝ) : ℝ := (1 - b / a) / S_of c k s
noncomputable def τ_of (a b h c e k s : ℝ) : ℝ :=
  wp_of a b h c e k / d0_of a b c k s

noncomputable def α_of (k : ℝ) : ℝ := if 1 ≤ k then k else 2 * k - 1
noncomputable def β_of (k : ℝ) : ℝ := if 1 ≤ k then 0 else k * (1 - k)
noncomputable def C1_den (a h c k : ℝ) : ℝ :=
  1 - β_of k * M_of a h c k * f_of c k
noncomputable def C1_of (a b h c e k s : ℝ) : ℝ :=
  (α_of k + β_of k * (M_of a h c k - f_of c k) +
    (α_of k ^ 2 / 4 + β_of k) * τ_of a b h c e k s) / C1_den a h c k
noncomputable def C2_of (a b h c e k s : ℝ) : ℝ :=
  1 / σ_of c k s + τ_of a b h c e k s / (4 * σ_of c k s ^ 2)
noncomputable def C_of (a b h c e k s : ℝ) : ℝ :=
  if 0 < C1_den a h c k then min (C1_of a b h c e k s) (C2_of a b h c e k s)
  else C2_of a b h c e k s

noncomputable def χ_of (a b h c e k s t : ℝ) : ℝ :=
  max (e - xm_of a h c e k s t) 0 *
    max (k - l_of c k / M_of a h c k - e * f_of c k / wp_of a b h c e k) 0 /
    d0_of a b c k s
noncomputable def ym_of (a b h c e k s : ℝ) : ℝ := 1 / C_of a b h c e k s
noncomputable def yp_of (a b h c e k s t : ℝ) : ℝ :=
  let χ := χ_of a b h c e k s t
  if χ < k then min (M_of a h c k) (l_of c k / (k - χ)) else M_of a h c k

/-- The seven `I_i(x, w, y)` evaluations for `i : Fin 7` (`A191` §2b). -/
noncomputable def Ival (a b h c e k s t lam x w y : ℝ) (i : Fin 7) : ℝ :=
  let f := f_of c k; let l := l_of c k; let m := m_of a h c k
  let S := S_of c k s; let δ := δ_of a b h c e k
  match i with
  | 0 => h * y - m + lam * (1 - δ + h * w - m * x)
  | 1 => 0
  | 2 => k * y - l + lam * (k * w - l * x - e * f)
  | 3 => y + f + lam * (w + f * x - e * f)
  | 4 => f + lam * f * (x - e)
  | 5 => lam
  | 6 => S + lam * (S * x + t - S * e)

/-- Range `Δ(x, w, y) = max_i I_i - min_i I_i`. -/
noncomputable def Δ_of (a b h c e k s t lam x w y : ℝ) : ℝ :=
  let I := Ival a b h c e k s t lam x w y
  univ.sup' univ_nonempty I - univ.inf' univ_nonempty I

/-! ## Step 2: `NeedlePhi` (18), inner length bound (15), outer bounds (16)–(17),
    and `boxApplies_of_needle_gram` -/

/-- The six evaluation corners `(x, w, y)` for `(15)`: `{T₁, T₂, T₃} × {y₋, y₊}`. -/
noncomputable def corner (a b h c e k s t : ℝ) (idx : Fin 6) : ℝ × ℝ × ℝ :=
  let M := M_of a h c k; let σ := σ_of c k s; let J := J_of c e k s t
  let xm := xm_of a h c e k s t; let xp := xp_of a b c e k s t
  let wp := wp_of a b h c e k
  let ym := ym_of a b h c e k s; let yp := yp_of a b h c e k s t
  match idx with
  | 0 => (xm, M * xm, ym)
  | 1 => (xm, M * xm, yp)
  | 2 => (xp, J + σ * xp, ym)
  | 3 => (xp, J + σ * xp, yp)
  | 4 => (wp / M, wp, ym)
  | 5 => (wp / M, wp, yp)

set_option maxHeartbeats 400000 in
/-- **Generalized parametric `boxApplies_of_needle_gram`**:
    Same as `WallBox.boxApplies_of_gram`, except the outer apex `Y` is allowed
    to project OUTSIDE `[0, √p]` (with extent `E = E_fac * √p`), directly
    matching Astra `A191` §2c–§2d. -/
theorem boxApplies_of_needle_gram {x : Fin 7 → ℝ³} (N : NF29 x)
    {a b h c e k s t lam μ_fac w_fac ρ_lo E_fac : ℝ}
    (hLt : Lt N a b h c e k s t)
    (hh_nn : 0 ≤ h) (hh_le1 : h ≤ 1) (hk_pos : 0 < k) (hg_pos : 0 < 1 + c - k)
    (hμ_nn : 0 ≤ μ_fac) (hw_nn : 0 ≤ w_fac) (hρlo_pos : 0 < ρ_lo) (hE_ge1 : 1 ≤ E_fac)
    (hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let X := x 4 - x 1; let Y := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4
    let g := 1 + c - k
    let nu := ⟪X, Y⟫ / YY; let v := ⟪Z, Y⟫ / YY; let w := v - nu; let x_ := g * nu + e
    let B := (g • X + e • Y) - x_ • Y; let H := P - w • Y
    let Nn := ⟪B, B⟫ / YY; let Dn := ⟪B, H⟫ / YY; let Ln := ⟪H, H⟫ / YY
    let pn := ⟪P, P⟫ / YY; let qn := ⟪Y - X, P⟫ / YY
    let y := Dn / Nn
    0 < Nn → 0 < Dn → 0 < pn →
    (max (1 : ℝ) k) ^ 2 * (Ln - Dn ^ 2 / Nn) ≤ w_fac ^ 2 * pn →
    √(Dn / (y + lam ^ 2 * Dn)) * Δ_of a b h c e k s t lam x_ w y ≤ μ_fac →
    ρ_lo ≤ √(⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) →
    max 1 (qn / pn) - min 0 (qn / pn) ≤ E_fac →
    w_fac * ρ_lo + μ_fac * E_fac < ρ_lo →
    BoxApplies (univ.image x) := by
  intro YY X Y Z P g nu v w x_ B H Nn Dn Ln pn qn y
    hNn_pos hDn_pos hpn_pos hQ_bd hμ_bd hρ_bd hE_bd hgap_n
  let f := 1 / g
  let l := 1 - f
  let m := (a - h) / g
  let S := s / g
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hF_eq : g • X + e • Y = B + x_ • Y := by dsimp only [B]; module
  have hH_eq : P = H + w • Y := by dsimp only [H]; module
  have hBY : ⟪B, Y⟫ = 0 := by
    have : ⟪B, Y⟫ = g * ⟪X, Y⟫ + e * YY - x_ * YY := by
      dsimp only [B]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]; dsimp only [x_, nu, g]; field_simp [hYY_ne]; ring
  have hHY : ⟪H, Y⟫ = 0 := by
    have : ⟪H, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ - w * YY := by
      dsimp only [H]
      rw [inner_sub_left, real_inner_smul_left, ← hP_eq, inner_sub_left]
    rw [this]; dsimp only [w, v, nu]; field_simp [hYY_ne]; ring
  have hYB : ⟪Y, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hYH : ⟪Y, H⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hX_BH : X = (1 / g) • B + nu • Y := by
    have hB_def : B = g • X + (e - x_) • Y := by dsimp only [B]; module
    rw [hB_def, smul_add, smul_smul, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul]
    have hcoef : (1 / g) * (e - x_) + nu = 0 := by dsimp only [x_, g]; field_simp [hg_pos.ne']; ring
    rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
  have hZ_BH : Z = H + (1 / g) • B + v • Y := by
    have h1 : Z = P + X := by dsimp only [P, Z, X]; module
    have h2 : w + nu = v := by dsimp only [w]; ring
    rw [h1, hH_eq, hX_BH]
    calc H + w • Y + ((1 / g) • B + nu • Y)
        = H + (1 / g) • B + (w + nu) • Y := by module
      _ = H + (1 / g) • B + v • Y := by rw [h2]
  obtain ⟨ha0, hb0, hh0, ha2, hb2, hh2, hs_eq, ht_eq⟩ := hLt
  set OY := 1 - δ_of a b h c e k + h * w - m * x_
  set AY := k * w - l * x_ - e * f
  set RY := S * x_ + t - S * e
  have hO_BH : x 0 - x 1 = h • H + (-m) • B + OY • Y := by
    have eO : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
      dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5, ha0, hb0, hh0]; simp only [nfP]; module
    rw [eO, hX_BH, hZ_BH]
    have h1 : (-a + h) * (1 / g) = -m := by dsimp only [m, g]; field_simp [hg_pos.ne']; ring
    have h2 : -a * nu + b + h * v = OY := by
      dsimp only [OY, δ_of, m_of, m, w, x_, g, g_of]; field_simp [hg_pos.ne']; ring
    calc (-a) • ((1 / g) • B + nu • Y) + b • Y + h • (H + (1 / g) • B + v • Y)
        = h • H + ((-a + h) * (1 / g)) • B + (-a * nu + b + h * v) • Y := by module
      _ = h • H + (-m) • B + OY • Y := by rw [h1, h2]
  have hA_BH : x 2 - x 1 = k • H + (-l) • B + AY • Y := by
    have eA : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
      dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5, ha2, hb2, hh2]; simp only [nfP]; module
    rw [eA, hX_BH, hZ_BH]
    have h1 : (-c + k) * (1 / g) = -l := by dsimp only [l, f, g]; field_simp [hg_pos.ne']; ring
    have h2 : -c * nu + (-e) + k * v = AY := by
      dsimp only [AY, l, f, w, x_, g]; field_simp [hg_pos.ne']; ring
    calc (-c) • ((1 / g) • B + nu • Y) + (-e) • Y + k • (H + (1 / g) • B + v • Y)
        = k • H + ((-c + k) * (1 / g)) • B + (-c * nu + (-e) + k * v) • Y := by module
      _ = k • H + (-l) • B + AY • Y := by rw [h1, h2]
  have hR_BH : x 6 - x 1 = S • B + RY • Y := by
    have eR : x 6 - x 1 = s • X + t • Y := by
      dsimp only [X, Y]; rw [N.x6, N.x1, N.x4, N.x5, hs_eq, ht_eq]; simp only [nfP]; module
    rw [eR, hX_BH]
    have h1 : s * (1 / g) = S := by dsimp only [S, g]; ring
    have h2 : s * nu + t = RY := by dsimp only [RY, S, x_, g]; field_simp [hg_pos.ne']; ring
    calc s • ((1 / g) • B + nu • Y) + t • Y
        = (s * (1 / g)) • B + (s * nu + t) • Y := by module
      _ = S • B + RY • Y := by rw [h1, h2]
  have hBB_eq : ⟪B, B⟫ = Nn * YY := by dsimp only [Nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hHH_eq : ⟪H, H⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBH_eq : ⟪B, H⟫ = Dn * YY := by dsimp only [Dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBB_pos : 0 < ⟪B, B⟫ := by rw [hBB_eq]; exact mul_pos hNn_pos hYY_pos
  have hy_pos : 0 < y := div_pos hDn_pos hNn_pos
  have hsh2Nn_pos : 0 < 1 + lam ^ 2 * Nn := by
    have : 0 ≤ lam ^ 2 * Nn := mul_nonneg (sq_nonneg lam) hNn_pos.le; linarith
  have hdenom_pos : 0 < √(1 + lam ^ 2 * Nn) := Real.sqrt_pos.2 hsh2Nn_pos
  have hsY_pos : 0 < √YY := Real.sqrt_pos.2 hYY_pos
  have hr_pos : 0 < √Nn := Real.sqrt_pos.2 hNn_pos
  set c_i := 1 / (√YY * √Nn * √(1 + lam ^ 2 * Nn))
  set i_vec : ℝ³ := c_i • (B + (lam * Nn) • Y)
  have hi_norm : ⟪i_vec, i_vec⟫ = 1 := by
    dsimp only [i_vec]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    rw [hYB, hBY, hBB_eq, show ⟪Y, Y⟫ = YY from rfl]
    have hsq : c_i * c_i = 1 / (YY * Nn * (1 + lam ^ 2 * Nn)) := by
      dsimp only [c_i]
      rw [one_div_mul_one_div, ← sq, mul_pow, mul_pow,
          Real.sq_sqrt hYY_pos.le, Real.sq_sqrt hNn_pos.le, Real.sq_sqrt hsh2Nn_pos.le]
    have hfac : c_i * (c_i * (Nn * YY + lam * Nn * 0) + lam * Nn * (c_i * (0 + lam * Nn * YY))) =
        (c_i * c_i) * (YY * Nn * (1 + lam ^ 2 * Nn)) := by ring
    rw [hfac, hsq]; field_simp [hYY_ne, hNn_pos.ne', hsh2Nn_pos.ne']
  -- j_vec via cross product Y × B
  set cp : ℝ³ := !₂[Y 1 * B 2 - Y 2 * B 1, Y 2 * B 0 - Y 0 * B 2, Y 0 * B 1 - Y 1 * B 0]
  have hinner3 (p1 p2 : ℝ³) : ⟪p1, p2⟫ = p1 0 * p2 0 + p1 1 * p2 1 + p1 2 * p2 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
  have hcp_Y : ⟪cp, Y⟫ = 0 := by rw [hinner3]; simp [cp]; ring
  have hcp_B : ⟪cp, B⟫ = 0 := by rw [hinner3]; simp [cp]; ring
  have hcp_sq : ⟪cp, cp⟫ = YY * ⟪B, B⟫ := by
    have h1 : ⟪cp, cp⟫ = ⟪Y, Y⟫ * ⟪B, B⟫ - ⟪Y, B⟫ ^ 2 := by
      simp only [hinner3, cp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [h1, hYB]; dsimp only [YY]; ring
  have hcp_pos : 0 < ⟪cp, cp⟫ := by rw [hcp_sq]; exact mul_pos hYY_pos hBB_pos
  have hcp_norm_pos : 0 < √⟪cp, cp⟫ := Real.sqrt_pos.2 hcp_pos
  set sgn : ℝ := if 0 ≤ ⟪cp, H⟫ then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  set j_vec : ℝ³ := (sgn / √⟪cp, cp⟫) • cp
  have hj_norm : ⟪j_vec, j_vec⟫ = 1 := by
    dsimp only [j_vec]; simp only [real_inner_smul_left, real_inner_smul_right]
    calc (sgn / √⟪cp, cp⟫) * ((sgn / √⟪cp, cp⟫) * ⟪cp, cp⟫)
        = (sgn * sgn) * (⟪cp, cp⟫ / (√⟪cp, cp⟫) ^ 2) := by ring
      _ = 1 * (⟪cp, cp⟫ / ⟪cp, cp⟫) := by rw [hsgn_sq, Real.sq_sqrt hcp_pos.le]
      _ = 1 := by field_simp [hcp_pos.ne']
  have hjY : ⟪j_vec, Y⟫ = 0 := by dsimp only [j_vec]; rw [real_inner_smul_left, hcp_Y]; ring
  have hjB : ⟪j_vec, B⟫ = 0 := by dsimp only [j_vec]; rw [real_inner_smul_left, hcp_B]; ring
  have hij : ⟪i_vec, j_vec⟫ = 0 := by
    dsimp only [i_vec]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_comm j_vec B, hjB, real_inner_comm j_vec Y, hjY]; ring
  set Q := ⟪j_vec, H⟫
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q, j_vec]; rw [real_inner_smul_left]; dsimp only [sgn]
    split_ifs with hs
    · positivity
    · have : ⟪cp, H⟫ < 0 := lt_of_not_ge hs
      rw [show -1 / √⟪cp, cp⟫ * ⟪cp, H⟫ = -⟪cp, H⟫ / √⟪cp, cp⟫ by ring]
      exact div_nonneg (by linarith) hcp_norm_pos.le
  have hQ_sq : Q ^ 2 = YY * (Ln - Dn ^ 2 / Nn) := by
    have hdet : ⟪cp, H⟫ ^ 2 = ⟪Y, Y⟫ * (⟪B, B⟫ * ⟪H, H⟫ - ⟪B, H⟫ ^ 2) := by
      have h1 := hBY; have h2 := hHY
      simp only [hinner3, cp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 ⊢
      linear_combination
        (-(Y 0 * H 0 + Y 1 * H 1 + Y 2 * H 2) * (B 0 * B 0 + B 1 * B 1 + B 2 * B 2)
          + 2 * (B 0 * H 0 + B 1 * H 1 + B 2 * H 2) * (B 0 * Y 0 + B 1 * Y 1 + B 2 * Y 2)) * h2
        + (-(B 0 * Y 0 + B 1 * Y 1 + B 2 * Y 2) * (H 0 * H 0 + H 1 * H 1 + H 2 * H 2)) * h1
    have h2 : Q ^ 2 = ⟪cp, H⟫ ^ 2 / ⟪cp, cp⟫ := by
      dsimp only [Q, j_vec]; rw [real_inner_smul_left]
      have : (sgn / √⟪cp, cp⟫ * ⟪cp, H⟫) ^ 2 = (sgn * sgn) * (⟪cp, H⟫ ^ 2 / (√⟪cp, cp⟫) ^ 2) := by ring
      rw [this, hsgn_sq, Real.sq_sqrt hcp_pos.le]; ring
    rw [h2, hdet, hcp_sq, hBB_eq, hHH_eq, hBH_eq, show ⟪Y, Y⟫ = YY from rfl]
    field_simp [hYY_ne, hNn_pos.ne']
  -- Inner box extents:
  set sc_i := √YY * √(Dn / (y + lam ^ 2 * Dn))
  have hsc_i_eq : √YY * √Nn / √(1 + lam ^ 2 * Nn) = sc_i := by
    dsimp only [sc_i]
    have hDn_eq : Dn = y * Nn := by dsimp only [y]; exact (div_mul_cancel₀ _ hNn_pos.ne').symm
    have h1 : Nn / (1 + lam ^ 2 * Nn) = Dn / (y + lam ^ 2 * Dn) := by
      rw [hDn_eq]; field_simp [hy_pos.ne', hNn_pos.ne', hsh2Nn_pos.ne']
    rw [mul_div_assoc, ← Real.sqrt_div hNn_pos.le, h1]
  have hi_eval (W' : ℝ³) :
      ⟪i_vec, W'⟫ = sc_i * (⟪B, W'⟫ / (Nn * YY) + lam * (⟪Y, W'⟫ / YY)) := by
    rw [← hsc_i_eq]; dsimp only [i_vec, c_i]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have hsq1 : (√YY) ^ 2 = YY := Real.sq_sqrt hYY_pos.le
    have hsq2 : (√Nn) ^ 2 = Nn := Real.sq_sqrt hNn_pos.le
    field_simp [hsY_pos.ne', hr_pos.ne', hdenom_pos.ne', hNn_pos.ne', hYY_ne]
    rw [hsq1, hsq2]; ring
  set I_fn := Ival a b h c e k s t lam x_ w y
  set I_min := univ.inf' univ_nonempty I_fn
  set I_max := univ.sup' univ_nonempty I_fn
  set a0 := ⟪i_vec, x 1⟫ + sc_i * I_min
  set μ := μ_fac * √YY
  set b0 := ⟪j_vec, x 1⟫
  set W := w_fac * √pn * √YY
  have hsc_i_pos : 0 < sc_i :=
    mul_pos hsY_pos (Real.sqrt_pos.2 (div_pos hDn_pos (by have : 0 ≤ lam ^ 2 * Dn := mul_nonneg (sq_nonneg lam) hDn_pos.le; linarith)))
  have hW_max : max (1 : ℝ) k * Q ≤ W := by
    have hL_nn : 0 ≤ max (1 : ℝ) k * Q := mul_nonneg (le_trans zero_le_one (le_max_left 1 k)) hQ_nn
    have hR_nn : 0 ≤ W := by positivity
    have hsq : (max (1 : ℝ) k * Q) ^ 2 ≤ W ^ 2 := by
      dsimp only [W]
      calc (max (1 : ℝ) k * Q) ^ 2 = (max (1 : ℝ) k) ^ 2 * Q ^ 2 := by ring
        _ = YY * ((max (1 : ℝ) k) ^ 2 * (Ln - Dn ^ 2 / Nn)) := by rw [hQ_sq]; ring
        _ ≤ YY * (w_fac ^ 2 * pn) := mul_le_mul_of_nonneg_left hQ_bd hYY_pos.le
        _ = (w_fac * √pn * √YY) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hpn_pos.le, Real.sq_sqrt hYY_pos.le]; ring
    nlinarith only [hsq, hL_nn, hR_nn]
  have hI_range_le : sc_i * (I_max - I_min) ≤ μ := by
    dsimp only [sc_i, μ, I_max, I_min, I_fn]
    have hΔ : univ.sup' univ_nonempty (Ival a b h c e k s t lam x_ w y) -
        univ.inf' univ_nonempty (Ival a b h c e k s t lam x_ w y) =
        Δ_of a b h c e k s t lam x_ w y := rfl
    rw [hΔ, mul_assoc]
    have := mul_le_mul_of_nonneg_left hμ_bd hsY_pos.le
    linarith only [this]
  have hbox_rel (idx : Fin 7) (val_j : ℝ)
      (hI_eq : ⟪B, x idx - x 1⟫ / (Nn * YY) + lam * (⟪Y, x idx - x 1⟫ / YY) = I_fn idx)
      (hj_eq : ⟪j_vec, x idx - x 1⟫ = val_j)
      (hj_bd : 0 ≤ val_j ∧ val_j ≤ W) :
      a0 ≤ ⟪i_vec, x idx⟫ ∧ ⟪i_vec, x idx⟫ ≤ a0 + μ ∧
      b0 ≤ ⟪j_vec, x idx⟫ ∧ ⟪j_vec, x idx⟫ ≤ b0 + W := by
    have hi_split : ⟪i_vec, x idx⟫ = ⟪i_vec, x 1⟫ + ⟪i_vec, x idx - x 1⟫ := by rw [inner_sub_right]; ring
    have hj_split : ⟪j_vec, x idx⟫ = ⟪j_vec, x 1⟫ + ⟪j_vec, x idx - x 1⟫ := by rw [inner_sub_right]; ring
    rw [hi_split, hj_split, hi_eval (x idx - x 1), hI_eq, hj_eq]
    have h1 : I_min ≤ I_fn idx := Finset.inf'_le I_fn (mem_univ idx)
    have h2 : I_fn idx ≤ I_max := Finset.le_sup' I_fn (mem_univ idx)
    refine ⟨by dsimp only [a0]; nlinarith only [hsc_i_pos, h1],
            by dsimp only [a0]; have := mul_le_mul_of_nonneg_left (show I_fn idx - I_min ≤ I_max - I_min by linarith) hsc_i_pos.le; linarith only [this, hI_range_le],
            by dsimp only [b0]; linarith only [hj_bd.1],
            by dsimp only [b0]; linarith only [hj_bd.2]⟩
  have hbox : ∀ v_pt ∈ univ.image x,
      a0 ≤ ⟪i_vec, v_pt⟫ ∧ ⟪i_vec, v_pt⟫ ≤ a0 + μ ∧
      b0 ≤ ⟪j_vec, v_pt⟫ ∧ ⟪j_vec, v_pt⟫ ≤ b0 + W := by
    intro v_pt hv_pt
    obtain ⟨idx, -, rfl⟩ := mem_image.1 hv_pt
    fin_cases idx
    · exact hbox_rel 0 (h * Q)
        (by rw [hO_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB, hYH, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, y, OY, m, m_of, g, g_of]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        (by rw [hO_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨mul_nonneg hh_nn hQ_nn, le_trans (mul_le_mul_of_nonneg_right (le_trans hh_le1 (le_max_left 1 k)) hQ_nn) hW_max⟩
    · exact hbox_rel 1 0 (by simp [I_fn, Ival]) (by simp) ⟨le_rfl, by positivity⟩
    · exact hbox_rel 2 (k * Q)
        (by rw [hA_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB, hYH, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, y, AY, l, l_of, f, f_of, g, g_of]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        (by rw [hA_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨mul_nonneg hk_pos.le hQ_nn, le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 k) hQ_nn) hW_max⟩
    · exact hbox_rel 3 Q
        (by change ⟪B, Z⟫ / (Nn * YY) + lam * (⟪Y, Z⟫ / YY) = _
            rw [hZ_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB, hYH, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, y, f, f_of, g, g_of, w, x_]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        (by change ⟪j_vec, Z⟫ = Q; rw [hZ_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨hQ_nn, le_trans (by have := le_max_left (1 : ℝ) k; nlinarith only [this, hQ_nn]) hW_max⟩
    · exact hbox_rel 4 0
        (by change ⟪B, X⟫ / (Nn * YY) + lam * (⟪Y, X⟫ / YY) = _
            rw [hX_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBY, hYB, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, f, f_of, g, g_of, x_, nu]; field_simp [hNn_pos.ne', hYY_ne, hg_pos.ne']; ring)
        (by change ⟪j_vec, X⟫ = 0; rw [hX_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; ring)
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 5 0
        (by change ⟪B, Y⟫ / (Nn * YY) + lam * (⟪Y, Y⟫ / YY) = _
            simp only [hBY, show ⟪Y, Y⟫ = YY from rfl]; dsimp only [I_fn, Ival]; field_simp [hYY_ne]; ring)
        (by change ⟪j_vec, Y⟫ = 0; exact hjY)
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 6 0
        (by rw [hR_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBY, hYB, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, S, S_of, g, g_of, RY]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        (by rw [hR_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; ring)
        ⟨le_rfl, by positivity⟩
  -- Outer orthonormal frame (u_vec, u'_vec) allowing apex outside [0, E]:
  have hPP_eq : ⟪P, P⟫ = pn * YY := by dsimp only [pn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hPP_pos : 0 < ⟪P, P⟫ := by rw [hPP_eq]; exact mul_pos hpn_pos hYY_pos
  set E := √⟪P, P⟫
  have hE_eq : E = √pn * √YY := by rw [show E = √(pn * YY) by rw [← hPP_eq], Real.sqrt_mul hpn_pos.le]
  have hsP_pos : 0 < E := Real.sqrt_pos.2 hPP_pos
  set u'_vec : ℝ³ := (1 / E) • P
  have hu'_norm : ⟪u'_vec, u'_vec⟫ = 1 := by
    dsimp only [u'_vec]; rw [real_inner_smul_left, real_inner_smul_right]
    rw [show 1 / E * (1 / E * ⟪P, P⟫) = ⟪P, P⟫ / E ^ 2 by ring, Real.sq_sqrt hPP_pos.le]
    field_simp [hPP_pos.ne']
  set q_vec : ℝ³ := (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P
  have hqP : ⟪q_vec, P⟫ = 0 := by
    dsimp only [q_vec]; rw [inner_sub_left, real_inner_smul_left]; field_simp [hPP_pos.ne']; ring
  set ρ := √⟪q_vec, q_vec⟫
  have hρ_lb_raw : ρ_lo * √YY ≤ ρ := by
    have h1 : √(⟪q_vec, q_vec⟫ / YY) = ρ / √YY := Real.sqrt_div real_inner_self_nonneg YY
    rw [h1, le_div_iff₀ hsY_pos] at hρ_bd
    exact hρ_bd
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hρlo_pos hsY_pos) hρ_lb_raw
  have hqq_pos : 0 < ⟪q_vec, q_vec⟫ := by
    have hsq : ρ ^ 2 = ⟪q_vec, q_vec⟫ := Real.sq_sqrt real_inner_self_nonneg
    nlinarith only [hρ_pos, hsq]
  set u_vec : ℝ³ := (1 / ρ) • q_vec
  have hu_norm : ⟪u_vec, u_vec⟫ = 1 := by
    dsimp only [u_vec]; rw [real_inner_smul_left, real_inner_smul_right]
    rw [show 1 / ρ * (1 / ρ * ⟪q_vec, q_vec⟫) = ⟪q_vec, q_vec⟫ / ρ ^ 2 by ring, Real.sq_sqrt real_inner_self_nonneg]
    field_simp [hqq_pos.ne']
  have huu' : ⟪u_vec, u'_vec⟫ = 0 := by
    dsimp only [u_vec, u'_vec]; rw [real_inner_smul_left, real_inner_smul_right, hqP]; ring
  have htu : ⟪u_vec, x 3⟫ = ⟪u_vec, x 4⟫ := by
    have : ⟪u_vec, x 3 - x 4⟫ = 0 := by
      change ⟪u_vec, P⟫ = 0; dsimp only [u_vec]; rw [real_inner_smul_left, hqP]; ring
    rw [inner_sub_right] at this; linarith only [this]
  have htF : ⟪u_vec, x 5⟫ = ⟪u_vec, x 4⟫ + ρ := by
    have hsub : x 5 - x 4 = Y - X := by dsimp only [Y, X]; module
    have : ⟪u_vec, x 5 - x 4⟫ = ρ := by
      rw [hsub]
      have hdecomp : Y - X = q_vec + (⟪Y - X, P⟫ / ⟪P, P⟫) • P := by dsimp only [q_vec]; module
      rw [hdecomp, inner_add_right, real_inner_smul_right]
      have hup : ⟪u_vec, P⟫ = 0 := by dsimp only [u_vec]; rw [real_inner_smul_left, hqP]; ring
      rw [hup, mul_zero, add_zero]
      dsimp only [u_vec]; rw [real_inner_smul_left]
      have hsq : ρ ^ 2 = ⟪q_vec, q_vec⟫ := Real.sq_sqrt real_inner_self_nonneg
      rw [← hsq]; field_simp [hρ_pos.ne']
    rw [inner_sub_right] at this; linarith only [this]
  have hu'u : ⟪u'_vec, x 3⟫ = ⟪u'_vec, x 4⟫ + E := by
    have : ⟪u'_vec, x 3 - x 4⟫ = E := by
      change ⟪u'_vec, P⟫ = E; dsimp only [u'_vec]; rw [real_inner_smul_left]
      have hsq : E ^ 2 = ⟪P, P⟫ := Real.sq_sqrt hPP_pos.le
      field_simp [hsP_pos.ne']; exact hsq.symm
    rw [inner_sub_right] at this; linarith only [this]
  have hF_u' : ⟪u'_vec, x 5⟫ = ⟪u'_vec, x 4⟫ + (qn / pn) * E := by
    have hsub : x 5 - x 4 = Y - X := by dsimp only [Y, X]; module
    have heval : ⟪u'_vec, x 5⟫ - ⟪u'_vec, x 4⟫ = ⟪Y - X, P⟫ / E := by
      rw [← inner_sub_right, hsub]; dsimp only [u'_vec]
      rw [real_inner_smul_left, real_inner_comm P (Y - X)]; ring
    have hq_raw : ⟪Y - X, P⟫ = qn * YY := by dsimp only [qn]; exact (div_mul_cancel₀ _ hYY_ne).symm
    have hratio : ⟪Y - X, P⟫ / E = (qn / pn) * E := by
      have hsq : E ^ 2 = pn * YY := by dsimp only [E]; rw [Real.sq_sqrt hPP_pos.le, hPP_eq]
      rw [hq_raw]; field_simp [hsP_pos.ne', hpn_pos.ne']
      calc qn * YY * pn = qn * (pn * YY) := by ring
        _ = qn * E ^ 2 := by rw [← hsq]
        _ = qn * E ^ 2 := rfl
    linarith only [heval, hratio]
  -- Outer u' interval [m_out, m_out + E_out] with E_out = E_fac * E
  set m_out := ⟪u'_vec, x 4⟫ + min 0 (qn / pn) * E
  set E_out := E_fac * E
  have hE_span : (max 1 (qn / pn) - min 0 (qn / pn)) * E ≤ E_out :=
    mul_le_mul_of_nonneg_right hE_bd hsP_pos.le
  have hmu : m_out ≤ ⟪u'_vec, x 3⟫ ∧ ⟪u'_vec, x 3⟫ ≤ m_out + E_out := by
    rw [hu'u]; dsimp only [m_out]
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (le_trans (min_le_left 0 (qn / pn)) zero_le_one) hsP_pos.le
      linarith only [this]
    · have := mul_le_mul_of_nonneg_right (le_max_left 1 (qn / pn)) hsP_pos.le
      linarith only [this, hE_span]
  have hml : m_out ≤ ⟪u'_vec, x 4⟫ ∧ ⟪u'_vec, x 4⟫ ≤ m_out + E_out := by
    dsimp only [m_out]
    refine ⟨?_, ?_⟩
    · have := mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 (qn / pn)) hsP_pos.le
      linarith only [this]
    · have h0 : min 0 (qn / pn) ≤ 0 := min_le_left 0 (qn / pn)
      have h1 : (0 : ℝ) ≤ max 1 (qn / pn) := le_trans zero_le_one (le_max_left 1 (qn / pn))
      have := mul_le_mul_of_nonneg_right (show 0 ≤ max 1 (qn / pn) - min 0 (qn / pn) by linarith) hsP_pos.le
      linarith only [this, hE_span, mul_le_mul_of_nonneg_right h1 hsP_pos.le]
  have hmF : m_out ≤ ⟪u'_vec, x 5⟫ ∧ ⟪u'_vec, x 5⟫ ≤ m_out + E_out := by
    rw [hF_u']; dsimp only [m_out]
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (min_le_right 0 (qn / pn)) hsP_pos.le
      linarith only [this]
    · have := mul_le_mul_of_nonneg_right (le_max_right 1 (qn / pn)) hsP_pos.le
      linarith only [this, hE_span]
  have hgap : W * ρ + μ * E_out < (⟪u'_vec, x 3⟫ - ⟪u'_vec, x 4⟫) * ρ := by
    have hdiff : ⟪u'_vec, x 3⟫ - ⟪u'_vec, x 4⟫ = E := by linarith only [hu'u]
    rw [hdiff]
    have hw1 : 0 ≤ 1 - w_fac := by
      by_contra hc; push Not at hc
      nlinarith only [hgap_n, hμ_nn, hE_ge1, hρlo_pos, hc]
    have h1 : μ_fac * E_fac * √YY < (1 - w_fac) * ρ_lo * √YY := by
      have : μ_fac * E_fac < (1 - w_fac) * ρ_lo := by linarith only [hgap_n]
      exact mul_lt_mul_of_pos_right this hsY_pos
    have h2 : (1 - w_fac) * ρ_lo * √YY ≤ (1 - w_fac) * ρ := by
      have := mul_le_mul_of_nonneg_left hρ_lb_raw hw1; linarith only [this]
    have h3 : μ_fac * E_fac * √YY < (1 - w_fac) * ρ := lt_of_lt_of_le h1 h2
    have h4 : (μ_fac * E_fac * √YY) * E < ((1 - w_fac) * ρ) * E :=
      mul_lt_mul_of_pos_right h3 hsP_pos
    dsimp only [W, μ, E_out]; rw [hE_eq] at h4 ⊢; linarith only [h4]
  exact Minimality.boxApplies_of_needleGap_core (univ.image x)
    i_vec j_vec u_vec u'_vec hi_norm hj_norm hij hu_norm hu'_norm huu'
    a0 b0 μ W hbox
    (x 3) (x 4) (x 5)
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 3)))
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 4)))
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 5)))
    ⟪u_vec, x 4⟫ ρ m_out E_out hρ_pos
    htu rfl htF hmu hml hmF hgap

/-! ## Step 3: N-level wall `WallNeedleN` and `wallNeedle_of` (`A191` §2d) -/

/-! ## Unconditional wall `WallNeedle2N` via `guards_of_walls` (`A192` §1, `HT494a`) -/

/-! ## `HT496a`: discharging `1 ≤ k → t < M * e` via `BranchK1.WallBranchK1N` -/

end Minimality.H29.WallNeedle
