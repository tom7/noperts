module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185
public import Minimality.Type29WallBox
public import Minimality.Type29BranchK1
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
noncomputable def νp_of (a b s t : ℝ) : ℝ := (b / a - t) / s

noncomputable def rm_of (c e k s t : ℝ) : ℝ := e + (1 - t) / S_of c k s
noncomputable def rp_of (a b h c e k : ℝ) : ℝ :=
  (1 - k * δ_of a b h c e k / h + e * f_of c k) / (k * M_of a h c k - l_of c k)
noncomputable def d0_of (a b c k s : ℝ) : ℝ := (1 - b / a) / S_of c k s
noncomputable def Dp_of (a b h c e k s t : ℝ) : ℝ :=
  (rp_of a b h c e k - xm_of a h c e k s t) * wp_of a b h c e k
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
noncomputable def L0_of (a b h c e k s : ℝ) : ℝ :=
  M_of a h c k + f_of c k * (M_of a h c k * C_of a b h c e k s - 1)

noncomputable def χ_of (a b h c e k s t : ℝ) : ℝ :=
  max (e - xm_of a h c e k s t) 0 *
    max (k - l_of c k / M_of a h c k - e * f_of c k / wp_of a b h c e k) 0 /
    d0_of a b c k s
noncomputable def ym_of (a b h c e k s : ℝ) : ℝ := 1 / C_of a b h c e k s
noncomputable def yp_of (a b h c e k s t : ℝ) : ℝ :=
  let χ := χ_of a b h c e k s t
  if χ < k then min (M_of a h c k) (l_of c k / (k - χ)) else M_of a h c k

noncomputable def P0_of (a b h c e k s t : ℝ) : ℝ :=
  M_of a h c k * rm_of c e k s t + δ_of a b h c e k / h
noncomputable def qm_of (a b h c e k : ℝ) : ℝ :=
  1 - f_of c k * (rp_of a b h c e k - e)
noncomputable def qp_of (c e k s t : ℝ) : ℝ :=
  1 - f_of c k * (rm_of c e k s t - e)
noncomputable def E0_of (a b h c e k s t : ℝ) : ℝ :=
  let P0 := P0_of a b h c e k s t
  1 + max (-qm_of a b h c e k) 0 / P0 + max (qp_of c e k s t / P0 - 1) 0
noncomputable def ρ0_of (a b h c e k s t : ℝ) : ℝ :=
  (1 - νp_of a b s t) / √(1 + τ_of a b h c e k s / M_of a h c k)

noncomputable def lam_of (a b h c e k s t : ℝ) : ℝ :=
  yp_of a b h c e k s t + f_of c k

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

/-- The scalar guards (`A191` (3)). -/
def Guards (a b h c e k s t : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < h ∧ 0 < k ∧ 0 < s ∧ 0 < t ∧
  1 < s ∧ t < 1 ∧ 1 < g_of c k ∧
  h ≤ 1 ∧ h < k ∧ 0 ≤ δ_of a b h c e k ∧
  0 < J_of c e k s t ∧ σ_of c k s < M_of a h c k ∧ 1 < k * M_of a h c k ∧
  b < a

/-- **Step 1 (`needle_scalar`, `A191` §1a–§1d equations `(7)–(12)`)**:
    Derives the axial triangle `(7)`, exchange & transverse bounds `(9)`,
    `L` bounds `(10)`, dual upper bounds `N ≤ C D`, `L ≤ L₀ D` `(11)`,
    and reverse bound `y₋ ≤ D/N ≤ y₊` `(12)`. -/
theorem needle_scalar {a b h c e k s t nu v w x_ N D L n d p : ℝ}
    (hG : Guards a b h c e k s t)
    (hw_def : w = v - nu) (hx_def : x_ = g_of c k * nu + e)
    (hn_def : n = N + x_ ^ 2) (hd_def : d = D + x_ * w) (hp_def : p = L + w ^ 2)
    (hYT : w ≤ M_of a h c k * x_)
    (hUY : J_of c e k s t + σ_of c k s * x_ ≤ w)
    (hv_le : a * v ≤ b)
    (hCP : rm_of c e k s t * w ≤ d)
    (hEP : M_of a h c k * d + (δ_of a b h c e k / h) * w ≤ p)
    (hOAP : (m_of a h c k - l_of c k) * d + (k - h) * p ≤
      (1 - δ_of a b h c e k + e * f_of c k) * w)
    (hZV : L ≤ (M_of a h c k - f_of c k) * D + M_of a h c k * f_of c k * N)
    (hAX_neg : nu ≤ 0 → k * D - l_of c k * N + (x_ - e) * (k * w - l_of c k * x_ - e * f_of c k) ≤ 0)
    (hAX_pos : 0 ≤ nu → k * D - l_of c k * N ≤ 0)
    (hZR : σ_of c k s ^ 2 * N - σ_of c k s * D < (J_of c e k s t + σ_of c k s * x_) * (w - (J_of c e k s t + σ_of c k s * x_)))
    (hfar_lt : k < 1 → n ≤ (2 * k - 1) * d + k * (1 - k) * p)
    (hfar_ge : 1 ≤ k → n ≤ k * d)
    (hN_pos : 0 < N) :
    let M := M_of a h c k; let f := f_of c k; let σ := σ_of c k s
    let xm := xm_of a h c e k s t; let xp := xp_of a b c e k s t
    let wp := wp_of a b h c e k
    let rm := rm_of c e k s t; let rp := rp_of a b h c e k
    let d0 := d0_of a b c k s; let Dp := Dp_of a b h c e k s t
    let τ := τ_of a b h c e k s
    let C := C_of a b h c e k s; let L0 := L0_of a b h c e k s
    let ym := ym_of a b h c e k s; let yp := yp_of a b h c e k s t
    (xm ≤ x_ ∧ x_ ≤ xp ∧ M * xm ≤ w ∧ w ≤ wp ∧ 0 < x_ ∧ 0 < w ∧ nu ≤ νp_of a b s t) ∧
    (w + f * x_ ≤ B0_of a b c e k) ∧
    (rm * w ≤ d ∧ d ≤ rp * w ∧ d0 * w ≤ D ∧ D ≤ Dp ∧ w ^ 2 / D ≤ τ ∧ 0 < d0 ∧ 0 < D) ∧
    (M * D ≤ L ∧ L ≤ (M - f) * D + M * f * N ∧ D ≤ M * N) ∧
    (N ≤ C * D ∧ L ≤ L0 * D) ∧
    (ym ≤ D / N ∧ D / N ≤ yp) := by
  obtain ⟨ha, hb, hc, he, hh, hk, hs, ht_pos, hs1, ht1, hg1, hh1, hhk, hδ, hJ, hσM, hkM, hba⟩ := hG
  set g := g_of c k; set f := f_of c k; set l := l_of c k
  set m := m_of a h c k; set M := M_of a h c k
  set S := S_of c k s; set σ := σ_of c k s
  set δ := δ_of a b h c e k; set J := J_of c e k s t
  set B0 := B0_of a b c e k
  set xm := xm_of a h c e k s t; set xp := xp_of a b c e k s t
  set wp := wp_of a b h c e k
  set rm := rm_of c e k s t; set rp := rp_of a b h c e k
  set d0 := d0_of a b c k s; set Dp := Dp_of a b h c e k s t
  set τ := τ_of a b h c e k s
  set C := C_of a b h c e k s; set L0 := L0_of a b h c e k s
  set ym := ym_of a b h c e k s; set yp := yp_of a b h c e k s t
  have hg_pos : 0 < g := by linarith only [hg1]
  have hg_ne : g_of c k ≠ 0 := hg_pos.ne'
  have hf_pos : 0 < f := div_pos one_pos hg_pos
  have hf_lt1 : f < 1 := by dsimp only [f, f_of]; rw [div_lt_one hg_pos]; exact hg1
  have hl_pos : 0 < l := by dsimp only [l, l_of]; linarith only [hf_lt1]
  have hS_pos : 0 < S := div_pos hs hg_pos
  have hσ_pos : 0 < σ := by
    dsimp only [σ, σ_of, S_of, f_of]
    rw [show s / g - 1 / g = (s - 1) / g by ring]
    exact div_pos (by linarith only [hs1]) hg_pos
  have hM_pos : 0 < M := lt_trans hσ_pos hσM
  have hMσ_pos : 0 < M - σ := by linarith only [hσM]
  have hkM_l_pos : 0 < k * M - l := by
    have : l < 1 := by dsimp only [l, l_of]; linarith only [hf_pos]
    linarith only [hkM, this]
  -- (7): Axial triangle
  have hwf : w + f * x_ ≤ B0 := by
    have hv_ub : v ≤ b / a := by rw [le_div_iff₀ ha]; linarith only [hv_le]
    have hfx : f * x_ - e * f = nu := by
      dsimp only [f, f_of]; rw [hx_def]; field_simp [hg_ne]; ring
    dsimp only [B0, B0_of, f, f_of] at hfx ⊢
    linarith only [hw_def, hv_ub, hfx]
  have hxm_pos : 0 < xm := div_pos hJ hMσ_pos
  have hxm_le : xm ≤ x_ := by
    dsimp only [xm, xm_of]; rw [div_le_iff₀ hMσ_pos]; linarith only [hYT, hUY]
  have hx_pos : 0 < x_ := lt_of_lt_of_le hxm_pos hxm_le
  have hMx_le_w : M * xm ≤ w := by
    have h1 : M * xm ≤ M * x_ := mul_le_mul_of_nonneg_left hxm_le hM_pos.le
    have h2 : M * xm = J + σ * xm := by
      dsimp only [xm, xm_of, M, J, σ]
      have hne : M_of a h c k - σ_of c k s ≠ 0 := hMσ_pos.ne'
      field_simp [hne]; ring
    have h3 : J + σ * xm ≤ J + σ * x_ := by
      nlinarith only [hσ_pos, hxm_le]
    linarith only [h2, h3, hUY]
  have hw_pos : 0 < w := lt_of_lt_of_le (mul_pos hM_pos hxm_pos) hMx_le_w
  have hxp_ge : x_ ≤ xp := by
    have h1 : S * x_ = σ * x_ + f * x_ := by dsimp only [σ, σ_of, S, f]; ring
    dsimp only [xp, xp_of]; rw [le_div_iff₀ hS_pos]
    linarith only [h1, hUY, hwf]
  have hwp_ge : w ≤ wp := by
    have h1fM_pos : 0 < 1 + f / M := by
      have : 0 < f / M := div_pos hf_pos hM_pos; linarith
    dsimp only [wp, wp_of]; rw [le_div_iff₀ h1fM_pos]
    have h1 : w / M ≤ x_ := by rw [div_le_iff₀ hM_pos]; linarith only [hYT]
    have h2 : f * (w / M) ≤ f * x_ := mul_le_mul_of_nonneg_left h1 hf_pos.le
    have h3 : w * (1 + f / M) = w + f * (w / M) := by field_simp [hM_pos.ne']
    linarith only [h2, h3, hwf]
  have hν_ub : nu ≤ νp_of a b s t := by
    have h1 : nu = f * (x_ - e) := by
      dsimp only [f, f_of]; rw [hx_def]; field_simp [hg_ne]; ring
    have h2 : f * (x_ - e) ≤ f * (xp - e) := mul_le_mul_of_nonneg_left (by linarith only [hxp_ge]) hf_pos.le
    have h3 : f * (xp - e) = νp_of a b s t := by
      dsimp only [xp, xp_of, B0_of, J_of, S_of, σ_of, f, f_of, νp_of]
      field_simp [hg_ne, hs.ne', ha.ne']; ring
    linarith only [h1, h2, h3]
  -- (9): Exchange and transverse bounds
  have hrm_le : rm * w ≤ d := hCP
  have hrp_ge : d ≤ rp * w := by
    have hkh_nn : 0 ≤ k - h := by linarith only [hhk]
    have h1 := mul_le_mul_of_nonneg_left hEP hkh_nn
    have h2 : (m - l + (k - h) * M) = k * M - l := by
      dsimp only [M, M_of, m]; field_simp [hh.ne']; ring
    have h3 : 1 - δ + e * f - (k - h) * (δ / h) = 1 - k * δ / h + e * f := by
      field_simp [hh.ne']; ring
    have h4 : (k * M - l) * d ≤ (1 - k * δ / h + e * f) * w := by
      have h_sub : (m - l) * d + (k - h) * (M * d + δ / h * w) ≤ (1 - δ + e * f) * w := by
        linarith only [h1, hOAP]
      have hlhs : (m - l) * d + (k - h) * (M * d) = (k * M - l) * d := by
        have := congrArg (· * d) h2; linarith only [this]
      have hrhs : (1 - δ + e * f) * w - (k - h) * (δ / h * w) = (1 - k * δ / h + e * f) * w := by
        have := congrArg (· * w) h3; linarith only [this]
      linarith only [h_sub, hlhs, hrhs]
    dsimp only [rp, rp_of]
    rw [div_mul_eq_mul_div, le_div_iff₀ hkM_l_pos]; linarith only [h4]
  have hd0_pos : 0 < d0 := by
    dsimp only [d0, d0_of]
    have hlt : b / a < 1 := by rw [div_lt_one ha]; exact hba
    exact div_pos (by linarith only [hlt]) hS_pos
  have hd0_eq : rm - xp = d0 := by
    dsimp only [rm, rm_of, xp, xp_of, B0_of, J_of, σ_of, d0, d0_of, S_of, f_of]
    field_simp [hg_ne, hs.ne', ha.ne']; ring
  have hd0_le_D : d0 * w ≤ D := by
    have h1 : (rm - x_) * w ≤ d - x_ * w := by linarith only [hrm_le]
    have h2 : d0 * w ≤ (rm - x_) * w := by
      rw [← hd0_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [hxp_ge]) hw_pos.le
    linarith only [h1, h2, hd_def]
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hd0_pos hw_pos) hd0_le_D
  have hD_le_Dp : D ≤ Dp := by
    have h1 : d - x_ * w ≤ (rp - x_) * w := by linarith only [hrp_ge]
    have h2 : (rp - x_) * w ≤ (rp - xm) * w :=
      mul_le_mul_of_nonneg_right (by linarith only [hxm_le]) hw_pos.le
    have hrp_xm_nn : 0 ≤ rp - xm := by
      have : 0 ≤ (rp - xm) * w := by linarith only [hd_def, hD_pos, h1, h2]
      exact nonneg_of_mul_nonneg_left this hw_pos
    have h3 : (rp - xm) * w ≤ (rp - xm) * wp :=
      mul_le_mul_of_nonneg_left hwp_ge hrp_xm_nn
    dsimp only [Dp, Dp_of]; linarith only [hd_def, h1, h2, h3]
  have hw2_D_le_τ : w ^ 2 / D ≤ τ := by
    rw [div_le_iff₀ hD_pos]
    have h1 : d0 * w ^ 2 ≤ w * D := by
      have := mul_le_mul_of_nonneg_left hd0_le_D hw_pos.le; linarith only [this]
    have h2 : w * D ≤ wp * D := mul_le_mul_of_nonneg_right hwp_ge hD_pos.le
    have h3 : d0 * τ = wp := by dsimp only [τ, τ_of]; exact mul_div_cancel₀ _ hd0_pos.ne'
    have h4 : d0 * w ^ 2 ≤ d0 * (τ * D) := by rw [← mul_assoc, h3]; linarith only [h1, h2]
    exact le_of_mul_le_mul_left h4 hd0_pos
  -- (10): L bounds
  have hMD_le_L : M * D ≤ L := by
    have h1 : M * x_ - w ≥ 0 := by linarith only [hYT]
    have h2 : 0 ≤ δ / h := div_nonneg hδ hh.le
    have h3 : M * D + (M * x_ - w + δ / h) * w ≤ L := by
      rw [hd_def, hp_def] at hEP; linarith only [hEP]
    nlinarith only [h3, h1, h2, hw_pos]
  have hD_le_MN : D ≤ M * N := by
    have h1 : M * D ≤ (M - f) * D + M * f * N := le_trans hMD_le_L hZV
    have h2 : f * D ≤ M * f * N := by linarith only [h1]
    have h3 : D * f ≤ (M * N) * f := by linarith only [h2]
    exact le_of_mul_le_mul_right h3 hf_pos
  -- (11): Dual upper bounds C1, C2
  have hC2_bd : N ≤ C2_of a b h c e k s * D := by
    set z := J + σ * x_
    have hzw : z * (w - z) ≤ w ^ 2 / 4 := by nlinarith only [sq_nonneg (z - w / 2)]
    have h1 : σ ^ 2 * N - σ * D ≤ w ^ 2 / 4 := le_trans hZR.le hzw
    have h2 : w ^ 2 ≤ τ * D := by
      have := (div_le_iff₀ hD_pos).mp hw2_D_le_τ; exact this
    have h3 : σ ^ 2 * N ≤ σ * D + τ * D / 4 := by linarith only [h1, h2]
    have h4 : N ≤ (1 / σ + τ / (4 * σ ^ 2)) * D := by
      have hpos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
      calc N = σ ^ 2 * N / σ ^ 2 := by field_simp [hσ_pos.ne']
        _ ≤ (σ * D + τ * D / 4) / σ ^ 2 := div_le_div_of_nonneg_right h3 hpos.le
        _ = (1 / σ + τ / (4 * σ ^ 2)) * D := by field_simp [hσ_pos.ne']
    exact h4
  have hC1_bd : 0 < C1_den a h c k → N ≤ C1_of a b h c e k s * D := by
    intro hden
    set α := α_of k; set β := β_of k
    have hβ_nn : 0 ≤ β := by
      dsimp only [β, β_of]; split_ifs with hk1
      · exact le_rfl
      · exact mul_nonneg hk.le (by linarith only [hk1])
    have hn_le : n ≤ α * d + β * p := by
      dsimp only [α, β, α_of, β_of]; split_ifs with hk1
      · simpa using hfar_ge hk1
      · exact hfar_lt (lt_of_not_ge hk1)
    have hp_ub : p ≤ (M - f) * D + M * f * N + w ^ 2 := by rw [hp_def]; linarith only [hZV]
    have h1 : N + x_ ^ 2 ≤ α * (D + x_ * w) + β * ((M - f) * D + M * f * N + w ^ 2) := by
      have := mul_le_mul_of_nonneg_left hp_ub hβ_nn
      rw [hn_def, hd_def] at hn_le; linarith only [hn_le, this]
    have hsq : α * x_ * w - x_ ^ 2 ≤ α ^ 2 / 4 * w ^ 2 := by
      nlinarith only [sq_nonneg (x_ - α * w / 2)]
    have h2 : (1 - β * M * f) * N ≤ (α + β * (M - f)) * D + (α ^ 2 / 4 + β) * w ^ 2 := by
      linarith only [h1, hsq]
    have hcoef_nn : 0 ≤ α ^ 2 / 4 + β := by positivity
    have hw2_le : w ^ 2 ≤ τ * D := (div_le_iff₀ hD_pos).mp hw2_D_le_τ
    have h3 : (1 - β * M * f) * N ≤ (α + β * (M - f) + (α ^ 2 / 4 + β) * τ) * D := by
      have := mul_le_mul_of_nonneg_left hw2_le hcoef_nn
      linarith only [h2, this]
    have hden' : 0 < 1 - β * M * f := hden
    dsimp only [C1_of, C1_den]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden']; linarith only [h3]
  have hN_le_CD : N ≤ C * D := by
    dsimp only [C, C_of]; split_ifs with hden
    · change N ≤ min (C1_of a b h c e k s) (C2_of a b h c e k s) * D
      rw [min_mul_of_nonneg _ _ hD_pos.le]
      exact le_min (hC1_bd hden) hC2_bd
    · exact hC2_bd
  have hL_le_L0D : L ≤ L0 * D := by
    have hMf_nn : 0 ≤ M * f := mul_nonneg hM_pos.le hf_pos.le
    have h1 : M * f * N ≤ M * f * (C * D) := mul_le_mul_of_nonneg_left hN_le_CD hMf_nn
    dsimp only [L0, L0_of]; linarith only [hZV, h1]
  -- (12): Reverse bound ym ≤ D/N ≤ yp
  have hC_pos : 0 < C := by
    have : 0 < C * D := lt_of_lt_of_le hN_pos hN_le_CD
    exact pos_of_mul_pos_left this hD_pos.le
  have hym_le : ym ≤ D / N := by
    dsimp only [ym, ym_of]
    rw [div_le_div_iff₀ hC_pos hN_pos]; linarith only [hN_le_CD]
  have hy_le_M : D / N ≤ M := by
    rw [div_le_iff₀ hN_pos]; exact hD_le_MN
  have hχ_bd : k * D - l * N ≤ χ_of a b h c e k s t * D := by
    rcases le_or_gt 0 nu with hnu_nn | hnu_neg
    · have h0 := hAX_pos hnu_nn
      have hχ_nn : 0 ≤ χ_of a b h c e k s t := by
        dsimp only [χ_of]
        exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hd0_pos.le
      have := mul_nonneg hχ_nn hD_pos.le
      linarith only [h0, this]
    · have h0 := hAX_neg hnu_neg.le
      have hx_le_e : x_ ≤ e := by
        have : g * nu < 0 := mul_neg_of_pos_of_neg hg_pos hnu_neg
        rw [hx_def]; linarith only [this]
      have hAY_ub : k * w - l * x_ - e * f ≤ (k - l / M - e * f / wp) * w := by
        have h1 : w / M ≤ x_ := by rw [div_le_iff₀ hM_pos]; linarith only [hYT]
        have h2 : l / M * w ≤ l * x_ := by
          have := mul_le_mul_of_nonneg_left h1 hl_pos.le
          have : l * (w / M) = l / M * w := by ring
          linarith only [‹l * (w / M) ≤ l * x_›, this]
        have hwp_pos : 0 < wp := lt_of_lt_of_le hw_pos hwp_ge
        have h3 : e * f / wp * w ≤ e * f := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hwp_pos]
          exact mul_le_mul_of_nonneg_left hwp_ge (mul_pos he hf_pos).le
        linarith only [h2, h3]
      have h1 : (e - x_) * (k * w - l * x_ - e * f) ≤
          max (e - xm) 0 * max (k - l / M - e * f / wp) 0 * w := by
        have hex_nn : 0 ≤ e - x_ := by linarith only [hx_le_e]
        have hex_le : e - x_ ≤ max (e - xm) 0 :=
          le_trans (by linarith only [hxm_le]) (le_max_left _ _)
        have h2 : (e - x_) * (k * w - l * x_ - e * f) ≤
            (e - x_) * (max (k - l / M - e * f / wp) 0 * w) := by
          apply mul_le_mul_of_nonneg_left _ hex_nn
          exact le_trans hAY_ub (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le)
        have h3 : (e - x_) * (max (k - l / M - e * f / wp) 0 * w) ≤
            max (e - xm) 0 * (max (k - l / M - e * f / wp) 0 * w) :=
          mul_le_mul_of_nonneg_right hex_le (mul_nonneg (le_max_right _ _) hw_pos.le)
        linarith only [h2, h3]
      have h4 : k * D - l * N ≤ (e - x_) * (k * w - l * x_ - e * f) := by
        linarith only [h0]
      have h5 : max (e - xm) 0 * max (k - l / M - e * f / wp) 0 * w ≤
          χ_of a b h c e k s t * D := by
        dsimp only [χ_of]
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0_pos]
        have hprod_nn : 0 ≤ max (e - xm) 0 * max (k - l / M - e * f / wp) 0 :=
          mul_nonneg (le_max_right _ _) (le_max_right _ _)
        have := mul_le_mul_of_nonneg_left hd0_le_D hprod_nn
        linarith only [this]
      linarith only [h4, h1, h5]
  have hy_le_yp : D / N ≤ yp := by
    dsimp only [yp, yp_of]
    split_ifs with hχk
    · refine le_min hy_le_M ?_
      rw [div_le_div_iff₀ hN_pos (by linarith only [hχk])]
      linarith only [hχ_bd]
    · exact hy_le_M
  exact ⟨⟨hxm_le, hxp_ge, hMx_le_w, hwp_ge, hx_pos, hw_pos, hν_ub⟩,
         hwf,
         ⟨hrm_le, hrp_ge, hd0_le_D, hD_le_Dp, hw2_D_le_τ, hd0_pos, hD_pos⟩,
         ⟨hMD_le_L, hZV, hD_le_MN⟩,
         ⟨hN_le_CD, hL_le_L0D⟩,
         ⟨hym_le, hy_le_yp⟩⟩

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

/-- Value of `D₊ * Δ(x, w, y)² / (y + λ² * D₊)` at a corner. -/
noncomputable def mu2_at (a b h c e k s t lam : ℝ) (c_pt : ℝ × ℝ × ℝ) : ℝ :=
  let Dp := Dp_of a b h c e k s t
  Dp * Δ_of a b h c e k s t lam c_pt.1 c_pt.2.1 c_pt.2.2 ^ 2 / (c_pt.2.2 + lam ^ 2 * Dp)

/-- Squared inner width ratio `A₀ = K² (1 - 1 / (C L₀))` (`A191` §2d). -/
noncomputable def A0_of (a b h c e k s : ℝ) : ℝ :=
  (max (1 : ℝ) k) ^ 2 * (1 - 1 / (C_of a b h c e k s * L0_of a b h c e k s))

/-- Squared outer/length ratio `B₁ = (E₀² / ρ₀²) max_corners [D₊ Δ² / (y + λ² D₊)]` (`A191` §2d). -/
noncomputable def B1_of (a b h c e k s t : ℝ) : ℝ :=
  let lam := lam_of a b h c e k s t
  let E0 := E0_of a b h c e k s t
  let ρ0 := ρ0_of a b h c e k s t
  (E0 ^ 2 / ρ0 ^ 2) * univ.sup' univ_nonempty (fun idx : Fin 6 =>
    mu2_at a b h c e k s t lam (corner a b h c e k s t idx))

/-- The rational needle test (`A191` (18)): `Φ > 0` iff `1 - A₀ - B₁ > 0 ∧ (1 - A₀ - B₁)² > 4 A₀ B₁`. -/
def NeedlePhi (a b h c e k s t : ℝ) : Prop :=
  let A0 := A0_of a b h c e k s
  let B1 := B1_of a b h c e k s t
  0 < 1 - A0 - B1 ∧ 4 * A0 * B1 < (1 - A0 - B1) ^ 2

/-- `NeedlePhi` implies `√A₀ + √B₁ < 1` (for `A₀, B₁ ≥ 0`). -/
lemma sqrt_add_sqrt_lt_one {A0 B1 : ℝ} (hA : 0 ≤ A0) (hB : 0 ≤ B1)
    (h1 : 0 < 1 - A0 - B1) (h2 : 4 * A0 * B1 < (1 - A0 - B1) ^ 2) :
    √A0 + √B1 < 1 := by
  have hsA : 0 ≤ √A0 := Real.sqrt_nonneg A0
  have hsB : 0 ≤ √B1 := Real.sqrt_nonneg B1
  have hsq : (2 * √A0 * √B1) ^ 2 < (1 - A0 - B1) ^ 2 := by
    have : (2 * √A0 * √B1) ^ 2 = 4 * (√A0) ^ 2 * (√B1) ^ 2 := by ring
    rw [this, Real.sq_sqrt hA, Real.sq_sqrt hB]; exact h2
  have hprod : 2 * √A0 * √B1 < 1 - A0 - B1 := by nlinarith only [hsq, h1, hsA, hsB]
  have hsum_sq : (√A0 + √B1) ^ 2 < 1 := by
    have : (√A0 + √B1) ^ 2 = (√A0) ^ 2 + (√B1) ^ 2 + 2 * √A0 * √B1 := by ring
    rw [this, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith only [hprod]
  nlinarith only [hsum_sq, hsA, hsB]

/-- Concavity of `√` on nonnegative reals (proved directly by squaring). -/
lemma sqrt_concave {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * √a + θ * √b ≤ √((1 - θ) * a + θ * b) := by
  have hl : 0 ≤ (1 - θ) * √a + θ * √b :=
    add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg a)) (mul_nonneg hθ0 (Real.sqrt_nonneg b))
  have hr : 0 ≤ √((1 - θ) * a + θ * b) := Real.sqrt_nonneg _
  have hsq : ((1 - θ) * √a + θ * √b) ^ 2 ≤ (1 - θ) * a + θ * b := by
    have h2ab : 2 * √a * √b ≤ a + b := by
      have : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
      have he : (√a - √b) ^ 2 = (√a) ^ 2 - 2 * √a * √b + (√b) ^ 2 := by ring
      rw [he, Real.sq_sqrt ha, Real.sq_sqrt hb] at this; linarith only [this]
    have hl_eq : ((1 - θ) * √a + θ * √b) ^ 2 =
        (1 - θ) ^ 2 * a + θ ^ 2 * b + (1 - θ) * θ * (2 * √a * √b) := by
      have : ((1 - θ) * √a + θ * √b) ^ 2 =
          (1 - θ) ^ 2 * (√a) ^ 2 + θ ^ 2 * (√b) ^ 2 + (1 - θ) * θ * (2 * √a * √b) := by ring
      rw [this, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [hl_eq]
    have hθ1' : 0 ≤ 1 - θ := by linarith only [hθ1]
    have hmul := mul_le_mul_of_nonneg_left h2ab (mul_nonneg hθ1' hθ0)
    linarith only [hmul]
  have hθ1' : 0 ≤ 1 - θ := by linarith only [hθ1]
  have hr_sq : (√((1 - θ) * a + θ * b)) ^ 2 = (1 - θ) * a + θ * b :=
    Real.sq_sqrt (add_nonneg (mul_nonneg hθ1' ha) (mul_nonneg hθ0 hb))
  nlinarith only [hsq, hr_sq, hl, hr]

/-- Any `(x, w)` in the axial triangle `{w ≤ M x, J + σ x ≤ w, w + f x ≤ B₀}` is a
    convex combination of the three vertices `T₁, T₂, T₃` (`A191` §1a (7)). -/
lemma axial_triangle_bary {M σ f J B0 x w : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hf : 0 < f) (hσM : σ < M)
    (h1 : w ≤ M * x) (h2 : J + σ * x ≤ w) (h3 : w + f * x ≤ B0) :
    let xm := J / (M - σ)
    let xp := (B0 - J) / (σ + f)
    let wp := B0 / (1 + f / M)
    let t1 := M * (xp - x) - (w - (J + σ * x))
    ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
      x = α₁ * xm + α₂ * xp + α₃ * (wp / M) ∧
      w = α₁ * (M * xm) + α₂ * (J + σ * xp) + α₃ * wp := by
  intro xm xp wp
  have hMσ : 0 < M - σ := by linarith only [hσM]
  have hσf : 0 < σ + f := by linarith only [hσ, hf]
  have hMf : 0 < M + f := by linarith only [hM, hf]
  have h1fM : 0 < 1 + f / M := by have : 0 < f / M := div_pos hf hM; linarith
  -- Slack variables for the three edges of the triangle:
  set s1 := M * x - w
  set s2 := w - (J + σ * x)
  set s3 := B0 - (w + f * x)
  have hs1 : 0 ≤ s1 := by linarith only [h1]
  have hs2 : 0 ≤ s2 := by linarith only [h2]
  have hs3 : 0 ≤ s3 := by linarith only [h3]
  -- Exact sum of slacks weighted by edge lengths:
  set Δ := (M - σ) * B0 - (M + f) * J
  have hsum : (σ + f) * s1 + (M + f) * s2 + (M - σ) * s3 = Δ := by
    dsimp only [s1, s2, s3, Δ]; ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [← hsum]; positivity
  by_cases hΔ0 : Δ = 0
  · -- Degenerate singleton triangle: T₁ = T₂ = T₃ = (x, w)
    have hs1_0 : s1 = 0 := by nlinarith only [hsum, hΔ0, hσf, hMf, hMσ, hs1, hs2, hs3]
    have hs2_0 : s2 = 0 := by nlinarith only [hsum, hΔ0, hσf, hMf, hMσ, hs1, hs2, hs3]
    refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
    · have : x = xm := by
        dsimp only [xm]; rw [eq_div_iff hMσ.ne']; dsimp only [s1, s2] at hs1_0 hs2_0; linarith
      simpa using this
    · have hx_eq : x = xm := by
        dsimp only [xm]; rw [eq_div_iff hMσ.ne']; dsimp only [s1, s2] at hs1_0 hs2_0; linarith
      dsimp only [s1] at hs1_0; rw [← hx_eq]; linarith
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    refine ⟨(M - σ) * s3 / Δ, (σ + f) * s1 / Δ, (M + f) * s2 / Δ,
            div_nonneg (mul_nonneg hMσ.le hs3) hΔ_pos.le,
            div_nonneg (mul_nonneg hσf.le hs1) hΔ_pos.le,
            div_nonneg (mul_nonneg hMf.le hs2) hΔ_pos.le,
            ?_, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_eq_one_iff_eq hΔ_pos.ne']
      linarith only [hsum]
    · dsimp only [xm, xp, wp, s1, s2, s3, Δ]
      have hne1 : M - σ ≠ 0 := hMσ.ne'
      have hne2 : σ + f ≠ 0 := hσf.ne'
      have hne3 : 1 + f / M ≠ 0 := h1fM.ne'
      have hne4 : M ≠ 0 := hM.ne'
      have hne5 : (M - σ) * B0 - (M + f) * J ≠ 0 := hΔ_pos.ne'
      field_simp [hne1, hne2, hne3, hne4, hne5]; ring
    · dsimp only [xm, xp, wp, s1, s2, s3, Δ]
      have hne1 : M - σ ≠ 0 := hMσ.ne'
      have hne2 : σ + f ≠ 0 := hσf.ne'
      have hne3 : 1 + f / M ≠ 0 := h1fM.ne'
      have hne4 : M ≠ 0 := hM.ne'
      have hne5 : (M - σ) * B0 - (M + f) * J ≠ 0 := hΔ_pos.ne'
      field_simp [hne1, hne2, hne3, hne4, hne5]; ring

/-- `Ival` is affine in `(x, w, y)`: preserved under convex combinations. -/
lemma Ival_convex (a b h c e k s t lam : ℝ) (i : Fin 7)
    (α₁ α₂ α₃ : ℝ) (hsum : α₁ + α₂ + α₃ = 1)
    (x1 w1 y1 x2 w2 y2 x3 w3 y3 : ℝ) :
    Ival a b h c e k s t lam (α₁ * x1 + α₂ * x2 + α₃ * x3)
        (α₁ * w1 + α₂ * w2 + α₃ * w3) (α₁ * y1 + α₂ * y2 + α₃ * y3) i =
      α₁ * Ival a b h c e k s t lam x1 w1 y1 i +
      α₂ * Ival a b h c e k s t lam x2 w2 y2 i +
      α₃ * Ival a b h c e k s t lam x3 w3 y3 i := by
  fin_cases i <;> dsimp only [Ival] <;>
    (rw [show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]; ring)

/-- **Inner-length bound (`A191` §2b (15))**:
    If `mu2_at ≤ u²` at all 6 corners `{T₁, T₂, T₃} × {y₋, y₊}`, then for any
    `(x, w)` in the axial triangle, `y ∈ [y₋, y₊]`, and `0 < D ≤ D₊`,
    `√(D / (y + λ² D)) * Δ(x, w, y) ≤ u`. -/
theorem inner_length_bound {a b h c e k s t lam x w y D u : ℝ}
    (hG : Guards a b h c e k s t)
    (hD_pos : 0 < D) (hD_le : D ≤ Dp_of a b h c e k s t)
    (h1 : w ≤ M_of a h c k * x)
    (h2 : J_of c e k s t + σ_of c k s * x ≤ w)
    (h3 : w + f_of c k * x ≤ B0_of a b c e k)
    (hym_pos : 0 < ym_of a b h c e k s)
    (hy_lo : ym_of a b h c e k s ≤ y) (hy_hi : y ≤ yp_of a b h c e k s t)
    (hu_nn : 0 ≤ u)
    (hcorners : ∀ idx : Fin 6,
      mu2_at a b h c e k s t lam (corner a b h c e k s t idx) ≤ u ^ 2) :
    √(D / (y + lam ^ 2 * D)) * Δ_of a b h c e k s t lam x w y ≤ u := by
  obtain ⟨ha, hb, hc, he, hh, hk, hs, ht_pos, hs1, ht1, hg1, hh1, hhk, hδ, hJ, hσM, hkM, hba⟩ := hG
  set M := M_of a h c k; set f := f_of c k; set σ := σ_of c k s
  set J := J_of c e k s t; set B0 := B0_of a b c e k
  set Dp := Dp_of a b h c e k s t
  set ym := ym_of a b h c e k s; set yp := yp_of a b h c e k s t
  have hg_pos : 0 < g_of c k := by linarith only [hg1]
  have hf_pos : 0 < f := div_pos one_pos hg_pos
  have hσ_pos : 0 < σ := by
    dsimp only [σ, σ_of, S_of, f_of]
    rw [show s / g_of c k - 1 / g_of c k = (s - 1) / g_of c k by ring]
    exact div_pos (by linarith only [hs1]) hg_pos
  have hM_pos : 0 < M := lt_trans hσ_pos hσM
  have hDp_pos : 0 < Dp := lt_of_lt_of_le hD_pos hD_le
  have hy_pos : 0 < y := lt_of_lt_of_le hym_pos hy_lo
  have hyp_pos : 0 < yp := lt_of_lt_of_le hy_pos hy_hi
  have hsf_eq : σ + f = S_of c k s := by
    dsimp only [σ, σ_of, f, f_of, S_of]; ring
  obtain ⟨α₁, α₂, α₃, hα1, hα2, hα3, hαsum, hx_eq, hw_eq⟩ :=
    axial_triangle_bary hM_pos hσ_pos hf_pos hσM h1 h2 h3
  have hx_eq' : x = α₁ * xm_of a h c e k s t + α₂ * xp_of a b c e k s t + α₃ * (wp_of a b h c e k / M) := by
    simpa [xm_of, xp_of, wp_of, hsf_eq] using hx_eq
  have hw_eq' : w = α₁ * (M * xm_of a h c e k s t) + α₂ * (J + σ * xp_of a b c e k s t) + α₃ * wp_of a b h c e k := by
    simpa [xm_of, xp_of, wp_of, hsf_eq] using hw_eq
  -- Endpoint bound helper for any pair (i, j) and any corner index:
  have hpair_corner (i j : Fin 7) (idx : Fin 6) :
      √Dp * (Ival a b h c e k s t lam (corner a b h c e k s t idx).1
                (corner a b h c e k s t idx).2.1
                (corner a b h c e k s t idx).2.2 i -
             Ival a b h c e k s t lam (corner a b h c e k s t idx).1
                (corner a b h c e k s t idx).2.1
                (corner a b h c e k s t idx).2.2 j) ≤
        u * √((corner a b h c e k s t idx).2.2 + lam ^ 2 * Dp) := by
    set cpt := corner a b h c e k s t idx
    have hcy_pos : 0 < cpt.2.2 := by
      fin_cases idx <;> dsimp only [cpt, corner] <;> assumption
    have hden_pos : 0 < cpt.2.2 + lam ^ 2 * Dp := by
      have : 0 ≤ lam ^ 2 * Dp := mul_nonneg (sq_nonneg lam) hDp_pos.le; linarith
    have hdiff_le : Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 i -
        Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 j ≤
        Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 := by
      dsimp only [Δ_of]
      linarith [Finset.le_sup' (Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) (mem_univ i),
                Finset.inf'_le (Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) (mem_univ j)]
    have hΔ_nn : 0 ≤ Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 := by
      dsimp only [Δ_of]
      linarith [Finset.inf'_le (Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) (mem_univ (1 : Fin 7)),
                Finset.le_sup' (Ival a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) (mem_univ (1 : Fin 7))]
    have hsq : Dp * (Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) ^ 2 ≤
        u ^ 2 * (cpt.2.2 + lam ^ 2 * Dp) := by
      have := hcorners idx
      dsimp only [mu2_at] at this
      exact (div_le_iff₀ hden_pos).mp this
    have hΔ_bd : √Dp * Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 ≤
        u * √(cpt.2.2 + lam ^ 2 * Dp) := by
      have hl : 0 ≤ √Dp * Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2 :=
        mul_nonneg (Real.sqrt_nonneg _) hΔ_nn
      have hr : 0 ≤ u * √(cpt.2.2 + lam ^ 2 * Dp) := mul_nonneg hu_nn (Real.sqrt_nonneg _)
      have hl2 : (√Dp * Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) ^ 2 =
          Dp * (Δ_of a b h c e k s t lam cpt.1 cpt.2.1 cpt.2.2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hDp_pos.le]
      have hr2 : (u * √(cpt.2.2 + lam ^ 2 * Dp)) ^ 2 = u ^ 2 * (cpt.2.2 + lam ^ 2 * Dp) := by
        rw [mul_pow, Real.sq_sqrt hden_pos.le]
      nlinarith only [hsq, hl, hr, hl2, hr2]
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_le (Real.sqrt_nonneg _)) hΔ_bd
  -- Convex combination in y:
  have hpair_y (i j : Fin 7) (i0 i1 : Fin 6) (tx tw : ℝ)
      (h0 : corner a b h c e k s t i0 = (tx, tw, ym))
      (h1 : corner a b h c e k s t i1 = (tx, tw, yp)) :
      √Dp * (Ival a b h c e k s t lam tx tw y i - Ival a b h c e k s t lam tx tw y j) ≤
        u * √(y + lam ^ 2 * Dp) := by
    by_cases hymp : yp = ym
    · have hy_eq : y = ym := by linarith only [hy_lo, hy_hi, hymp]
      have := hpair_corner i j i0; rw [h0, ← hy_eq] at this; exact this
    · have hgap : 0 < yp - ym := sub_pos.2 (lt_of_le_of_ne (le_trans hy_lo hy_hi) (Ne.symm hymp))
      set θ := (y - ym) / (yp - ym)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hy_lo]) hgap.le
      have hθ1 : θ ≤ 1 := (div_le_one hgap).mpr (by linarith only [hy_hi])
      have hy_cc : (1 - θ) * ym + θ * yp = y := by dsimp only [θ]; field_simp [hgap.ne']; ring
      have hI_i := Ival_convex a b h c e k s t lam i (1 - θ) θ 0 (by ring) tx tw ym tx tw yp 0 0 0
      have hI_j := Ival_convex a b h c e k s t lam j (1 - θ) θ 0 (by ring) tx tw ym tx tw yp 0 0 0
      have hx_c : (1 - θ) * tx + θ * tx + 0 * 0 = tx := by ring
      have hw_c : (1 - θ) * tw + θ * tw + 0 * 0 = tw := by ring
      rw [hx_c, hw_c, show (1 - θ) * ym + θ * yp + 0 * 0 = y by linarith only [hy_cc], zero_mul, add_zero] at hI_i hI_j
      have hb0 := hpair_corner i j i0; rw [h0] at hb0
      have hb1 := hpair_corner i j i1; rw [h1] at hb1
      have hlin : √Dp * (Ival a b h c e k s t lam tx tw y i - Ival a b h c e k s t lam tx tw y j) ≤
          u * ((1 - θ) * √(ym + lam ^ 2 * Dp) + θ * √(yp + lam ^ 2 * Dp)) := by
        rw [hI_i, hI_j]
        have := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 1 - θ by linarith only [hθ1])
        have := mul_le_mul_of_nonneg_left hb1 hθ0
        linarith
      have hconc := sqrt_concave
        (a := ym + lam ^ 2 * Dp) (b := yp + lam ^ 2 * Dp) (θ := θ)
        (by have : 0 ≤ lam ^ 2 * Dp := mul_nonneg (sq_nonneg lam) hDp_pos.le; linarith)
        (by have : 0 ≤ lam ^ 2 * Dp := mul_nonneg (sq_nonneg lam) hDp_pos.le; linarith)
        hθ0 hθ1
      have heq_y : (1 - θ) * (ym + lam ^ 2 * Dp) + θ * (yp + lam ^ 2 * Dp) = y + lam ^ 2 * Dp := by
        linear_combination hy_cc
      rw [heq_y] at hconc
      exact le_trans hlin (mul_le_mul_of_nonneg_left hconc hu_nn)
  -- Now convex combination across T₁, T₂, T₃:
  have hpair_all (i j : Fin 7) :
      √Dp * (Ival a b h c e k s t lam x w y i - Ival a b h c e k s t lam x w y j) ≤
        u * √(y + lam ^ 2 * Dp) := by
    have ht1 := hpair_y i j 0 1 (xm_of a h c e k s t) (M * xm_of a h c e k s t) rfl rfl
    have ht2 := hpair_y i j 2 3 (xp_of a b c e k s t) (J + σ * xp_of a b c e k s t) rfl rfl
    have ht3 := hpair_y i j 4 5 (wp_of a b h c e k / M) (wp_of a b h c e k) rfl rfl
    have hI_i := Ival_convex a b h c e k s t lam i α₁ α₂ α₃ hαsum
      (xm_of a h c e k s t) (M * xm_of a h c e k s t) y
      (xp_of a b c e k s t) (J + σ * xp_of a b c e k s t) y
      (wp_of a b h c e k / M) (wp_of a b h c e k) y
    have hI_j := Ival_convex a b h c e k s t lam j α₁ α₂ α₃ hαsum
      (xm_of a h c e k s t) (M * xm_of a h c e k s t) y
      (xp_of a b c e k s t) (J + σ * xp_of a b c e k s t) y
      (wp_of a b h c e k / M) (wp_of a b h c e k) y
    rw [← hx_eq', ← hw_eq', show α₁ * y + α₂ * y + α₃ * y = y by linear_combination y * hαsum] at hI_i hI_j
    rw [hI_i, hI_j]
    have q1 := mul_le_mul_of_nonneg_left ht1 hα1
    have q2 := mul_le_mul_of_nonneg_left ht2 hα2
    have q3 := mul_le_mul_of_nonneg_left ht3 hα3
    have hsum_u : (α₁ + α₂ + α₃) * (u * √(y + lam ^ 2 * Dp)) = u * √(y + lam ^ 2 * Dp) := by
      rw [hαsum, one_mul]
    linarith only [q1, q2, q3, hsum_u]
  -- Take sup' over i and inf' over j:
  obtain ⟨im, -, him⟩ := Finset.exists_mem_eq_sup' univ_nonempty (Ival a b h c e k s t lam x w y)
  obtain ⟨jn, -, hjn⟩ := Finset.exists_mem_eq_inf' univ_nonempty (Ival a b h c e k s t lam x w y)
  have hΔ_bd : √Dp * Δ_of a b h c e k s t lam x w y ≤ u * √(y + lam ^ 2 * Dp) := by
    dsimp only [Δ_of]; rw [him, hjn]; exact hpair_all im jn
  -- Monotonicity D / (y + λ² D) ≤ Dp / (y + λ² Dp):
  have hmono : √(D / (y + lam ^ 2 * D)) ≤ √(Dp / (y + lam ^ 2 * Dp)) := by
    apply Real.sqrt_le_sqrt
    have hd1 : 0 < y + lam ^ 2 * D := by have : 0 ≤ lam ^ 2 * D := mul_nonneg (sq_nonneg lam) hD_pos.le; linarith
    have hd2 : 0 < y + lam ^ 2 * Dp := by have : 0 ≤ lam ^ 2 * Dp := mul_nonneg (sq_nonneg lam) hDp_pos.le; linarith
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith only [hD_le, hy_pos]
  have hΔ_nn : 0 ≤ Δ_of a b h c e k s t lam x w y := by
    dsimp only [Δ_of]
    linarith [Finset.inf'_le (Ival a b h c e k s t lam x w y) (mem_univ (1 : Fin 7)),
              Finset.le_sup' (Ival a b h c e k s t lam x w y) (mem_univ (1 : Fin 7))]
  have hstep : √(Dp / (y + lam ^ 2 * Dp)) * Δ_of a b h c e k s t lam x w y ≤ u := by
    have hd2 : 0 < y + lam ^ 2 * Dp := by have : 0 ≤ lam ^ 2 * Dp := mul_nonneg (sq_nonneg lam) hDp_pos.le; linarith
    rw [Real.sqrt_div hDp_pos.le, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hd2)]
    exact hΔ_bd
  exact le_trans (mul_le_mul_of_nonneg_right hmono hΔ_nn) hstep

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
    let g := 1 + c - k; let f := 1 / g; let l := 1 - f
    let m := (a - h) / g; let S := s / g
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
  intro YY X Y Z P g f l m S nu v w x_ B H Nn Dn Ln pn qn y
  intro hNn_pos hDn_pos hpn_pos hQ_bd hμ_bd hρ_bd hE_bd hgap_n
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
            rw [hX_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB, hYH, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [I_fn, Ival, f, f_of, g, g_of, x_, nu]; field_simp [hNn_pos.ne', hYY_ne, hg_pos.ne']; ring)
        (by change ⟪j_vec, X⟫ = 0; rw [hX_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; ring)
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 5 0
        (by change ⟪B, Y⟫ / (Nn * YY) + lam * (⟪Y, Y⟫ / YY) = _
            simp only [hBY, show ⟪Y, Y⟫ = YY from rfl]; dsimp only [I_fn, Ival]; field_simp [hYY_ne]; ring)
        (by change ⟪j_vec, Y⟫ = 0; exact hjY)
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 6 0
        (by rw [hR_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB, hYH, show ⟪Y, Y⟫ = YY from rfl]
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

/-- **The parametric needle-region wall (`WallNeedleN`, Astra `A191`)**:
    On the main side, off the ties, under `Guards` (3), no `Nopert` satisfies the
    piecewise rational test `NeedlePhi` (18). -/
def WallNeedleN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  Guards (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
    ¬ NeedlePhi (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

set_option maxHeartbeats 600000 in
/-- Core engine returning both `ym ≤ yp` (A191 `(12)`) and `¬ NeedlePhi` (A191 `(18)`). -/
private theorem needle_core_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N)
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (htcse : N.t * -N.a2 ≠ N.s * -N.b2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hG : Guards (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t) :
    ym_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s ≤
      yp_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t ∧
    ¬ NeedlePhi (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := by
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith) hhk
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXn_raw, hAXp_raw, -, -, -, hZR_raw, hZV_raw, hv_raw, hflt_raw, hfge_raw⟩ := hC
  have ⟨ha, hb, hc, he, hh, hk, hs_pos, ht_pos, hs1, ht1, hg1, hh1, hhk', hδ_nn, hJ_pos, hσM, hkM, hba⟩ := hG
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set g := g_of c k; set f := f_of c k; set l := l_of c k
  set m := m_of a h c k; set M := M_of a h c k
  set S := S_of c k s; set σ := σ_of c k s
  set δ := δ_of a b h c e k; set J := J_of c e k s t
  have hg_pos : 0 < g := by linarith only [hg1]
  have hg_ne : g_of c k ≠ 0 := hg_pos.ne'
  have hf_pos : 0 < f := div_pos one_pos hg_pos
  have hS_pos : 0 < S := div_pos hs_pos hg_pos
  have hσ_pos : 0 < σ := by
    dsimp only [σ, σ_of, S_of, f_of]
    rw [show s / g_of c k - 1 / g_of c k = (s - 1) / g_of c k by ring]
    exact div_pos (by linarith only [hs1]) hg_pos
  have hM_pos : 0 < M := lt_trans hσ_pos hσM
  set F := g • X + e • Y
  set nu := ⟪X, Y⟫ / YY; set v := ⟪Z, Y⟫ / YY; set w := v - nu; set x_ := g * nu + e
  set B := F - x_ • Y; set H_v := P - w • Y
  set Nn := ⟪B, B⟫ / YY; set Dn := ⟪B, H_v⟫ / YY; set Ln := ⟪H_v, H_v⟫ / YY
  set nn := ⟪F, F⟫ / YY; set dn := ⟪F, P⟫ / YY; set pn := ⟪P, P⟫ / YY
  set qn := ⟪Y - X, P⟫ / YY
  -- Vector & inner-product identities
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hF_eq : F = B + x_ • Y := by dsimp only [B]; module
  have hH_eq : P = H_v + w • Y := by dsimp only [H_v]; module
  have hBY : ⟪B, Y⟫ = 0 := by
    have : ⟪B, Y⟫ = g * ⟪X, Y⟫ + e * YY - x_ * YY := by
      dsimp only [B, F]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]; dsimp only [x_, nu]; field_simp [hYY_ne]; ring
  have hHY : ⟪H_v, Y⟫ = 0 := by
    have : ⟪H_v, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ - w * YY := by
      dsimp only [H_v]; rw [inner_sub_left, real_inner_smul_left, ← hP_eq, inner_sub_left]
    rw [this]; dsimp only [w, v, nu]; field_simp [hYY_ne]; ring
  have hYB : ⟪Y, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hYH : ⟪Y, H_v⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hX_BH : X = f • B + nu • Y := by
    have hB_def : B = g • X + (e - x_) • Y := by dsimp only [B, F]; module
    rw [hB_def, smul_add, smul_smul, smul_smul,
        show f * g = 1 by dsimp only [f, f_of]; exact one_div_mul_cancel hg_ne, one_smul]
    have hcoef : f * (e - x_) + nu = 0 := by dsimp only [f, f_of, x_]; field_simp [hg_ne]; ring
    rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
  have hZ_BH : Z = H_v + f • B + v • Y := by
    have h1' : Z = P + X := by dsimp only [P, Z, X]; module
    have h2' : w + nu = v := by dsimp only [w]; ring
    rw [h1', hH_eq, hX_BH]
    calc H_v + w • Y + (f • B + nu • Y) = H_v + f • B + (w + nu) • Y := by module
      _ = H_v + f • B + v • Y := by rw [h2']
  have hBB_eq : ⟪B, B⟫ = Nn * YY := by dsimp only [Nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBH_eq : ⟪B, H_v⟫ = Dn * YY := by dsimp only [Dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hHB_eq : ⟪H_v, B⟫ = Dn * YY := by rw [real_inner_comm]; exact hBH_eq
  have hHH_eq : ⟪H_v, H_v⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hXY_eq : ⟪X, Y⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hYX_eq : ⟪Y, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY_eq
  have hZY_eq : ⟪Z, Y⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hYZ_eq : ⟪Y, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY_eq
  have hPY_eq : ⟪P, Y⟫ = w * YY := by rw [← hP_eq, inner_sub_left, hZY_eq, hXY_eq]; dsimp only [w]; ring
  have hYP_eq : ⟪Y, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY_eq
  have hFP_eq : ⟪F, P⟫ = dn * YY := by dsimp only [dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hPF_eq : ⟪P, F⟫ = dn * YY := by rw [real_inner_comm]; exact hFP_eq
  have hPP_eq : ⟪P, P⟫ = pn * YY := by dsimp only [pn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hFF_eq : ⟪F, F⟫ = nn * YY := by dsimp only [nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hn_def : nn = Nn + x_ ^ 2 := by
    have : ⟪F, F⟫ = ⟪B, B⟫ + x_ ^ 2 * YY := by
      rw [hF_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hBY, hYB, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [nn, Nn]; rw [this]; field_simp [hYY_ne]
  have hd_def : dn = Dn + x_ * w := by
    have : ⟪F, P⟫ = ⟪B, H_v⟫ + x_ * w * YY := by
      rw [hF_eq, hH_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hBY, hYH, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [dn, Dn]; rw [this]; field_simp [hYY_ne]
  have hp_def : pn = Ln + w ^ 2 := by
    have : ⟪P, P⟫ = ⟪H_v, H_v⟫ + w ^ 2 * YY := by
      rw [hH_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hHY, hYH, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [pn, Ln]; rw [this]; field_simp [hYY_ne]
  -- Non-degeneracy of B from N.hD : det3 E₁ E₂ E₃ ≠ 0
  have hX_E : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
  have hY_E : Y = N.E₂ := by dsimp only [Y]; rw [N.x5, N.x1]; simp only [nfP]; module
  have hZ_E : Z = -N.E₃ := by dsimp only [Z]; rw [N.x3, N.x1]; simp only [nfP]; module
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hX_par : N.E₁ = nu • N.E₂ := by rw [← hX_E, ← hY_E, hX_BH, hB0, smul_zero, zero_add]
    have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
      rw [hX_par]
      simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    exact N.hD hdet0
  have hNn_pos : 0 < Nn := div_pos (real_inner_self_pos.2 hB_ne) hYY_pos
  -- Translate the 10 CoreRows + CP_nonpos inequalities to normalized scalars
  have hYT_sc : w ≤ M * x_ := by
    have heval : ⟪Y, TT x a h c e k⟫ = (h * g * w - (a - h) * x_) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ_eq, hYX_eq, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [w, x_, g, g_of]; ring
    rw [heval] at hYT_raw
    have hneg : h * g * w - (a - h) * x_ ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    calc w = h * g * w / (h * g) := by field_simp [hh.ne', hg_ne]
      _ ≤ (a - h) * x_ / (h * g) := div_le_div_of_nonneg_right (by linarith) (mul_pos hh hg_pos).le
      _ = M * x_ := by dsimp only [M, M_of, m_of, g]; field_simp [hh.ne', hg_ne]
  have hUY_sc : J + σ * x_ ≤ w := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y := by
      dsimp only [Z, X, Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have heval : ⟪x 3 - x 6, Y⟫ = (w - J - σ * x_) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY_eq, hXY_eq, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [w, J, J_of, σ, σ_of, S_of, f_of, x_, g]; field_simp [hg_ne]; ring
    rw [heval] at hUY_raw
    have : 0 ≤ w - J - σ * x_ := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    linarith
  have hv_le : a * v ≤ b := by
    rw [show ⟪x 3 - x 1, x 5 - x 1⟫ = v * YY from hZY_eq] at hv_raw
    by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_right hc hYY_pos]
  have hCP_sc : rm_of c e k s t * w ≤ dn := by
    have eC : x 5 - x 6 = (-s) • X + (1 - t) • Y := by
      dsimp only [X, Y]; rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hFP_raw : ⟪F, P⟫ = g * ⟪X, P⟫ + e * w * YY := by
      dsimp only [F]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]; ring
    have heval : ⟪x 5 - x 6, P⟫ = (-S * dn + (S * e + (1 - t)) * w) * YY := by
      rw [eC, inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]
      have hXP : ⟪X, P⟫ = (dn - e * w) * YY / g := by
        have := hFP_raw; rw [hFP_eq] at this; field_simp [hg_ne]; linarith
      rw [hXP]; dsimp only [S, S_of, g]; field_simp [hg_ne]; ring
    rw [heval] at hCP_raw
    have hneg : -S * dn + (S * e + (1 - t)) * w ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    dsimp only [rm_of]
    rw [show (e + (1 - t) / S_of c k s) * w = (S * e + (1 - t)) * w / S by
      dsimp only [S, S_of]; field_simp [hg_ne, hs_pos.ne']]
    rw [div_le_iff₀ hS_pos]; linarith
  have hEP_sc : M * dn + (δ / h) * w ≤ pn := by
    have eO : x 0 - x 1 = h • H_v + (-m) • B + (1 - δ + h * w - m * x_) • Y := by
      have eO' : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
        dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO', hX_BH, hZ_BH]
      have h1' : (-a + h) * f = -m := by dsimp only [m, m_of, f, f_of, g]; field_simp [hg_ne]; ring
      have h2' : -a * nu + b + h * v = 1 - δ + h * w - m * x_ := by
        dsimp only [δ, δ_of, m, m_of, w, x_, g]; field_simp [hg_ne]; ring
      calc (-a) • (f • B + nu • Y) + b • Y + h • (H_v + f • B + v • Y)
          = h • H_v + ((-a + h) * f) • B + (-a * nu + b + h * v) • Y := by module
        _ = h • H_v + (-m) • B + (1 - δ + h * w - m * x_) • Y := by rw [h1', h2']
    have heval : ⟪x 0 - x 5, P⟫ = (h * pn - m * dn - δ * w) * YY := by
      have hsub : x 0 - x 5 = (x 0 - x 1) - Y := by dsimp only [Y]; module
      rw [hsub, inner_sub_left, eO, hH_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hHH_eq, hHB_eq, hBH_eq, hHY, hBY, hYH, hYB, show ⟪Y, Y⟫ = YY from rfl]
      rw [hp_def, hd_def]; ring
    rw [heval] at hEP_raw
    have hnn : 0 ≤ h * pn - m * dn - δ * w := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    calc M * dn + δ / h * w = (m * dn + δ * w) / h := by dsimp only [M, M_of, m]; field_simp [hh.ne']
      _ ≤ h * pn / h := div_le_div_of_nonneg_right (by linarith) hh.le
      _ = pn := by field_simp [hh.ne']
  have hOAP_sc : (m - l) * dn + (k - h) * pn ≤ (1 - δ + e * f) * w := by
    have eOA : x 0 - x 2 = (h - k) • P + (-(m - l)) • F + (1 - δ + e * f) • Y := by
      have eO' : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
        dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have eA' : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
        dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hX_F : X = f • F + (-e * f) • Y := by
        dsimp only [F]; rw [smul_add, smul_smul, smul_smul,
          show f * g = 1 by dsimp only [f, f_of]; exact one_div_mul_cancel hg_ne, one_smul]
        have : f * e + (-e * f) = 0 := by ring
        rw [add_assoc, ← add_smul, this, zero_smul, add_zero]
      have hZ_F : Z = P + X := by dsimp only [P, Z, X]; module
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, eO', eA', hZ_F, hX_F]
      have hc1 : (-a + c + h - k) * f = -(m - l) := by
        dsimp only [m, m_of, l, l_of, f, f_of]; field_simp [hg_ne]; dsimp only [g_of]; ring
      have hc2 : (-a + h) * (-e * f) + b - (-c + k) * (-e * f) + e = 1 - δ + e * f := by
        dsimp only [δ, δ_of, m_of, f, f_of]; field_simp [hg_ne]; dsimp only [g_of]; ring
      calc (-a) • (f • F + (-e * f) • Y) + b • Y + h • (P + (f • F + (-e * f) • Y)) -
            ((-c) • (f • F + (-e * f) • Y) + (-e) • Y + k • (P + (f • F + (-e * f) • Y)))
          = (h - k) • P + ((-a + c + h - k) * f) • F +
              ((-a + h) * (-e * f) + b - (-c + k) * (-e * f) + e) • Y := by module
        _ = (h - k) • P + (-(m - l)) • F + (1 - δ + e * f) • Y := by rw [hc1, hc2]
    have heval : ⟪x 0 - x 2, P⟫ = ((h - k) * pn - (m - l) * dn + (1 - δ + e * f) * w) * YY := by
      rw [eOA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hPP_eq, hFP_eq, hYP_eq]; ring
    rw [heval] at hOAP_raw
    have : 0 ≤ (h - k) * pn - (m - l) * dn + (1 - δ + e * f) * w := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    linarith
  have hZV_sc : Ln ≤ (M - f) * Dn + M * f * Nn := by
    set z_v := ⟪x 0 - x 1, Y⟫ / YY
    have eO : x 0 - x 1 = h • H_v + (-m) • B + (1 - δ + h * w - m * x_) • Y := by
      have eO' : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
        dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO', hX_BH, hZ_BH]
      have h1' : (-a + h) * f = -m := by dsimp only [m, m_of, f, f_of, g]; field_simp [hg_ne]; ring
      have h2' : -a * nu + b + h * v = 1 - δ + h * w - m * x_ := by
        dsimp only [δ, δ_of, m, m_of, w, x_, g]; field_simp [hg_ne]; ring
      calc (-a) • (f • B + nu • Y) + b • Y + h • (H_v + f • B + v • Y)
          = h • H_v + ((-a + h) * f) • B + (-a * nu + b + h * v) • Y := by module
        _ = h • H_v + (-m) • B + (1 - δ + h * w - m * x_) • Y := by rw [h1', h2']
    have hz_eq : z_v = 1 - δ + h * w - m * x_ := by
      dsimp only [z_v]; rw [eO, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hHY, hBY, show ⟪Y, Y⟫ = YY from rfl]; field_simp [hYY_ne]; ring
    have eV : (1 / h) • ((x 0 - x 1) - z_v • Y) = H_v + (-M) • B := by
      rw [eO, hz_eq]
      calc (1 / h) • (h • H_v + (-m) • B + (1 - δ + h * w - m * x_) • Y -
              (1 - δ + h * w - m * x_) • Y)
          = ((1 / h) * h) • H_v + ((1 / h) * (-m)) • B := by module
        _ = H_v + (-M) • B := by
            rw [one_div_mul_cancel hh.ne', one_smul]; congr 1; congr 1
            dsimp only [M, M_of, m]; ring
    have heval : ⟪Z, (1 / h) • ((x 0 - x 1) - z_v • Y)⟫ =
        (Ln - (M - f) * Dn - M * f * Nn) * YY := by
      rw [eV, hZ_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hHH_eq, hHB_eq, hBH_eq, hBB_eq, hHY, hBY, hYH, hYB]; ring
    rw [heval] at hZV_raw
    have : Ln - (M - f) * Dn - M * f * Nn ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    linarith
  have hA_BH : x 2 - x 1 = k • H_v + (-l) • B + (k * w - l * x_ - e * f) • Y := by
    have eA' : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
      dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [eA', hX_BH, hZ_BH]
    have h1' : (-c + k) * f = -l := by dsimp only [l, l_of, f, f_of]; field_simp [hg_ne]; dsimp only [g_of]; ring
    have h2' : -c * nu + (-e) + k * v = k * w - l * x_ - e * f := by
      dsimp only [l, l_of, f, f_of, w, x_, g]; field_simp [hg_ne]; dsimp only [g_of]; ring
    calc (-c) • (f • B + nu • Y) + (-e) • Y + k • (H_v + f • B + v • Y)
        = k • H_v + ((-c + k) * f) • B + (-c * nu + (-e) + k * v) • Y := by module
      _ = k • H_v + (-l) • B + (k * w - l * x_ - e * f) • Y := by rw [h1', h2']
  have hAX_neg : nu ≤ 0 →
      k * Dn - l * Nn + (x_ - e) * (k * w - l * x_ - e * f) ≤ 0 := by
    intro hnu
    have hraw := hAXn_raw (by rw [hXY_eq]; exact mul_nonpos_of_nonpos_of_nonneg hnu hYY_pos.le)
    have heval : ⟪x 2 - x 1, X⟫ =
        (k * Dn - l * Nn + (x_ - e) * (k * w - l * x_ - e * f)) * (YY / g) := by
      rw [hA_BH, hX_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hHB_eq, hBB_eq, hHY, hBY, hYH, hYB, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [f, f_of, x_, g]; field_simp [hg_ne]; ring
    rw [heval] at hraw
    by_contra hc; push Not at hc; linarith [mul_pos hc (div_pos hYY_pos hg_pos)]
  have hAX_pos : 0 ≤ nu → k * Dn - l * Nn ≤ 0 := by
    intro hnu
    have hraw := hAXp_raw (by rw [hXY_eq]; exact mul_nonneg hnu hYY_pos.le)
    have hvec : ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - YY • (x 4 - x 1) = (-(f * YY)) • B := by
      rw [show ⟪x 4 - x 1, x 5 - x 1⟫ = nu * YY from hXY_eq]
      change (nu * YY) • Y - YY • X = _
      rw [hX_BH]; module
    have heval : ⟪x 2 - x 1, ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - YY • (x 4 - x 1)⟫ =
        -(k * Dn - l * Nn) * (f * YY ^ 2) := by
      rw [hvec, hA_BH]
      simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, hHB_eq, hBB_eq, hYB]
      ring
    rw [heval] at hraw
    have hpos : 0 < f * YY ^ 2 := mul_pos hf_pos (sq_pos_of_pos hYY_pos)
    by_contra hc; push Not at hc
    have : 0 < (k * Dn - l * Nn) * (f * YY ^ 2) := mul_pos hc hpos
    linarith
  have hZR_sc : σ ^ 2 * Nn - σ * Dn < (J + σ * x_) * (w - (J + σ * x_)) := by
    have eR2 : x 6 - x 1 = S • B + (nu + (J + σ * x_)) • Y := by
      have eR' : x 6 - x 1 = s • X + t • Y := by
        dsimp only [X, Y]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [eR', hX_BH]
      have h1' : s * f = S := by dsimp only [S, S_of, f, f_of, g]; ring
      have h2' : s * nu + t = nu + (J + σ * x_) := by
        dsimp only [J, J_of, σ, σ_of, S_of, f_of, x_, g]; field_simp [hg_ne]; ring
      calc s • (f • B + nu • Y) + t • Y = (s * f) • B + (s * nu + t) • Y := by module
        _ = S • B + (nu + (J + σ * x_)) • Y := by rw [h1', h2']
    have eXR : x 4 - x 6 = (-σ) • B + (-(J + σ * x_)) • Y := by
      rw [show x 4 - x 6 = X - (x 6 - x 1) by dsimp only [X]; module, eR2, hX_BH]
      have h1' : f - S = -σ := by dsimp only [σ, σ_of, S, f]; ring
      calc f • B + nu • Y - (S • B + (nu + (J + σ * x_)) • Y)
          = (f - S) • B + (-(J + σ * x_)) • Y := by module
        _ = (-σ) • B + (-(J + σ * x_)) • Y := by rw [h1']
    have eZR : x 3 - x 6 = H_v + (-σ) • B + (w - (J + σ * x_)) • Y := by
      rw [show x 3 - x 6 = P + (x 4 - x 6) by dsimp only [P]; module, hH_eq, eXR]; module
    have heval : ⟪x 3 - x 6, x 4 - x 6⟫ = (σ ^ 2 * Nn - σ * Dn - (J + σ * x_) * (w - (J + σ * x_))) * YY := by
      rw [eZR, eXR]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hHB_eq, hBB_eq, hHY, hBY, hYH, hYB, show ⟪Y, Y⟫ = YY from rfl]; ring
    rw [heval] at hZR_raw
    by_contra hc; push Not at hc
    have hnn : 0 ≤ (σ ^ 2 * Nn - σ * Dn - (J + σ * x_) * (w - (J + σ * x_))) * YY :=
      mul_nonneg (by linarith only [hc]) hYY_pos.le
    linarith only [hZR_raw, hnn]
  have hfar_lt : k < 1 → nn ≤ (2 * k - 1) * dn + k * (1 - k) * pn := by
    intro hk1
    have hraw := hflt_raw hk1
    have eAX : x 2 - x 4 = k • P - F := by
      have eA' : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
        dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA']
      dsimp only [P, F, g, g_of, Z, X]; module
    have eAZ : x 2 - x 3 = (k - 1) • P - F := by
      rw [show x 2 - x 3 = (x 2 - x 4) - P by dsimp only [P]; module, eAX]; module
    have heval : ⟪x 2 - x 4, x 2 - x 3⟫ = (nn - (2 * k - 1) * dn - k * (1 - k) * pn) * YY := by
      rw [eAX, eAZ]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hPF_eq, hPP_eq, hFP_eq, hFF_eq]; ring
    rw [heval] at hraw
    have : nn - (2 * k - 1) * dn - k * (1 - k) * pn ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    linarith
  have hfar_ge : 1 ≤ k → nn ≤ k * dn := by
    intro hkge
    have hraw := hfge_raw hkge
    change ⟪F, F⟫ ≤ k * ⟪F, P⟫ at hraw
    rw [hFF_eq, hFP_eq] at hraw
    by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_right hc hYY_pos]
  -- Call needle_scalar (7)–(12)
  obtain ⟨⟨hxm_le, hxp_ge, hMx_le_w, hwp_ge, hx_pos, hw_pos, hν_ub⟩, hwf,
          ⟨hrm_le, hrp_ge, hd0_le_D, hD_le_Dp, hw2_D_le_τ, hd0_pos, hD_pos⟩,
          ⟨hMD_le_L, hZV_ub, hD_le_MN⟩,
          ⟨hN_le_CD, hL_le_L0D⟩,
          ⟨hym_le, hy_le_yp⟩⟩ :=
    needle_scalar hG rfl rfl hn_def hd_def hp_def hYT_sc hUY_sc hv_le hCP_sc hEP_sc
      hOAP_sc hZV_sc hAX_neg hAX_pos hZR_sc hfar_lt hfar_ge hNn_pos
  have hL_pos : 0 < Ln := lt_of_lt_of_le (mul_pos hM_pos hD_pos) hMD_le_L
  have hp_pos : 0 < pn := by rw [hp_def]; linarith only [hL_pos, sq_nonneg w]
  have hC_pos : 0 < C_of a b h c e k s := pos_of_mul_pos_left (lt_of_lt_of_le hNn_pos hN_le_CD) hD_pos.le
  have hL0_pos : 0 < L0_of a b h c e k s := pos_of_mul_pos_left (lt_of_lt_of_le hL_pos hL_le_L0D) hD_pos.le
  have hCL0_gt1 : 1 < C_of a b h c e k s * L0_of a b h c e k s := by
    have hcs : Dn ^ 2 < Nn * Ln := by
      -- Strict Cauchy-Schwarz from X, Y, Z independent
      have hnn_v : 0 ≤ ⟪H_v - (Dn / Nn) • B, H_v - (Dn / Nn) • B⟫ := real_inner_self_nonneg
      have hexp : ⟪H_v - (Dn / Nn) • B, H_v - (Dn / Nn) • B⟫ = (Ln - Dn ^ 2 / Nn) * YY := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hHB_eq, hHH_eq, hBH_eq, hBB_eq]; field_simp [hNn_pos.ne']; ring
      have hne0 : H_v - (Dn / Nn) • B ≠ 0 := by
        intro h0
        have hP_par : P = (Dn / Nn) • B + w • Y := by
          have : H_v = (Dn / Nn) • B := sub_eq_zero.mp h0
          rw [hH_eq, this]
        have hZ_par : Z = (f + Dn / Nn) • B + (w + nu) • Y := by
          have : Z = P + X := by dsimp only [P, Z, X]; module
          rw [this, hP_par, hX_BH]; module
        have hE3_span : N.E₃ = (-((f + Dn / Nn) * g)) • N.E₁ + (-((f + Dn / Nn) * (e - x_) + (w + nu))) • N.E₂ := by
          have hB_E : B = g • N.E₁ + (e - x_) • N.E₂ := by dsimp only [B, F]; rw [hX_E, hY_E]; module
          have h1' : -N.E₃ = (f + Dn / Nn) • (g • N.E₁ + (e - x_) • N.E₂) + (w + nu) • N.E₂ := by
            rw [← hZ_E, hZ_par, hB_E, hY_E]
          have h2' : N.E₃ = -((f + Dn / Nn) • (g • N.E₁ + (e - x_) • N.E₂) + (w + nu) • N.E₂) := by
            rw [← neg_neg N.E₃, h1']
          rw [h2']; module
        have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
          rw [hE3_span]
          simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
            star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        exact N.hD hdet0
      have hpos : 0 < (Ln - Dn ^ 2 / Nn) * YY := by rw [← hexp]; exact real_inner_self_pos.2 hne0
      have : 0 < Ln - Dn ^ 2 / Nn := by
        by_contra hc; push Not at hc
        have hnp : (Ln - Dn ^ 2 / Nn) * YY ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hYY_pos.le
        linarith only [hpos, hnp]
      rw [sub_pos, div_lt_iff₀ hNn_pos] at this; linarith
    have hmul : Nn * Ln ≤ (C_of a b h c e k s * L0_of a b h c e k s) * Dn ^ 2 := by
      have := mul_le_mul hN_le_CD hL_le_L0D hL_pos.le (mul_nonneg hC_pos.le hD_pos.le)
      linarith only [this]
    have hD2_pos : 0 < Dn ^ 2 := sq_pos_of_pos hD_pos
    have h1' : Dn ^ 2 < (C_of a b h c e k s * L0_of a b h c e k s) * Dn ^ 2 :=
      lt_of_lt_of_le hcs hmul
    exact lt_of_mul_lt_mul_right (by linarith only [h1']) hD2_pos.le
  -- (14): A₀ bound on inner width
  set A0 := A0_of a b h c e k s
  set B1 := B1_of a b h c e k s t
  set lam := lam_of a b h c e k s t
  set E0 := E0_of a b h c e k s t
  set ρ0 := ρ0_of a b h c e k s t
  have hA0_nn : 0 ≤ A0 := by
    dsimp only [A0, A0_of]
    exact mul_nonneg (sq_nonneg _) (by
      have : 1 / (C_of a b h c e k s * L0_of a b h c e k s) ≤ 1 := by
        rw [div_le_one (by linarith only [hCL0_gt1])]; exact hCL0_gt1.le
      linarith)
  have hQ_bd : (max (1 : ℝ) k) ^ 2 * (Ln - Dn ^ 2 / Nn) ≤ (√A0) ^ 2 * pn := by
    rw [Real.sq_sqrt hA0_nn]; dsimp only [A0, A0_of]
    have hQ_le : Ln - Dn ^ 2 / Nn ≤ (1 - 1 / (C_of a b h c e k s * L0_of a b h c e k s)) * Ln := by
      have h1' : Ln / (C_of a b h c e k s * L0_of a b h c e k s) ≤
          Dn / C_of a b h c e k s := by
        rw [div_le_div_iff₀ (by linarith only [hCL0_gt1]) hC_pos]
        have hmul_c : Ln * C_of a b h c e k s ≤ (L0_of a b h c e k s * Dn) * C_of a b h c e k s :=
          mul_le_mul_of_nonneg_right hL_le_L0D hC_pos.le
        have heq_r : (L0_of a b h c e k s * Dn) * C_of a b h c e k s =
            Dn * (C_of a b h c e k s * L0_of a b h c e k s) := by ring
        rw [heq_r] at hmul_c; exact hmul_c
      have h2' : Dn / C_of a b h c e k s ≤ Dn ^ 2 / Nn := by
        rw [div_le_div_iff₀ hC_pos hNn_pos]; nlinarith only [hN_le_CD, hD_pos]
      rw [sub_mul, one_mul, one_div_mul_eq_div]; linarith only [h1', h2']
    have hL_le_p : Ln ≤ pn := by rw [hp_def]; linarith only [sq_nonneg w]
    have hfac_nn : 0 ≤ 1 - 1 / (C_of a b h c e k s * L0_of a b h c e k s) := by
      have : 1 / (C_of a b h c e k s * L0_of a b h c e k s) ≤ 1 := by
        rw [div_le_one (by linarith only [hCL0_gt1])]; exact hCL0_gt1.le
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hL_le_p (mul_nonneg (sq_nonneg (max (1 : ℝ) k)) hfac_nn)
    rw [mul_assoc] at hstep2
    exact le_trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg _)) hstep2
  -- (15): inner length bound μ_fac
  set mu2_max := univ.sup' univ_nonempty (fun idx : Fin 6 =>
    mu2_at a b h c e k s t lam (corner a b h c e k s t idx))
  have hym_pos : 0 < ym_of a b h c e k s := div_pos one_pos hC_pos
  have hmu2_nn : 0 ≤ mu2_max := by
    refine le_trans ?_ (Finset.le_sup' (fun idx : Fin 6 =>
      mu2_at a b h c e k s t lam (corner a b h c e k s t idx)) (mem_univ (0 : Fin 6)))
    dsimp only [mu2_at, corner]
    have hDp_nn : 0 ≤ Dp_of a b h c e k s t := le_trans hD_pos.le hD_le_Dp
    exact div_nonneg (mul_nonneg hDp_nn (sq_nonneg _))
      (by have : 0 ≤ lam ^ 2 * Dp_of a b h c e k s t := mul_nonneg (sq_nonneg _) hDp_nn; linarith only [hym_pos, this])
  set μ_fac := √mu2_max
  have hμ_bd : √(Dn / (Dn / Nn + lam ^ 2 * Dn)) * Δ_of a b h c e k s t lam x_ w (Dn / Nn) ≤ μ_fac := by
    refine inner_length_bound hG hD_pos hD_le_Dp hYT_sc hUY_sc hwf hym_pos hym_le hy_le_yp
      (Real.sqrt_nonneg _) ?_
    intro idx
    rw [Real.sq_sqrt hmu2_nn]
    exact Finset.le_sup' (fun idx : Fin 6 =>
      mu2_at a b h c e k s t lam (corner a b h c e k s t idx)) (mem_univ idx)
  -- (16): outer axial distance bound ρ ≥ ρ₀
  have h1νp_pos : 0 < 1 - νp_of a b s t := by
    dsimp only [νp_of]
    have : b / a < 1 := by rw [div_lt_one ha]; exact hba
    have : (b / a - t) / s < 1 := by
      rw [div_lt_one hs_pos]; linarith only [this, ht_pos, hs1]
    linarith only [this]
  have hτ_nn : 0 ≤ τ_of a b h c e k s :=
    div_nonneg (le_trans hw_pos.le hwp_ge) hd0_pos.le
  have hρ0_pos : 0 < ρ0 := div_pos h1νp_pos (Real.sqrt_pos.2 (by
    have : 0 ≤ τ_of a b h c e k s / M := div_nonneg hτ_nn hM_pos.le; linarith))
  have hρ_bd : ρ0 ≤ √(⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
                          (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
    set q_vec := (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P
    set U_v := (1 / (√(Ln / pn) * √YY)) • (Y - (w / pn) • P)
    have hL_p_pos : 0 < Ln / pn := div_pos hL_pos hp_pos
    have hsLp_pos : 0 < √(Ln / pn) := Real.sqrt_pos.2 hL_p_pos
    have hsY_pos : 0 < √YY := Real.sqrt_pos.2 hYY_pos
    have hUY_sq : ⟪Y - (w / pn) • P, Y - (w / pn) • P⟫ = (Ln / pn) * YY := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hYP_eq, hPY_eq, hPP_eq, show ⟪Y, Y⟫ = YY from rfl]
      rw [hp_def]; field_simp [hp_pos.ne']; ring
    have hU_norm : ‖U_v‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      have : ⟪U_v, U_v⟫ = 1 := by
        dsimp only [U_v]; rw [real_inner_smul_left, real_inner_smul_right, hUY_sq]
        have hsq : (√(Ln / pn) * √YY) ^ 2 = (Ln / pn) * YY := by
          rw [mul_pow, Real.sq_sqrt hL_p_pos.le, Real.sq_sqrt hYY_pos.le]
        rw [show 1 / (√(Ln / pn) * √YY) * (1 / (√(Ln / pn) * √YY) * (Ln / pn * YY)) =
            (Ln / pn * YY) / (√(Ln / pn) * √YY) ^ 2 by ring, hsq]
        field_simp [(mul_pos hL_p_pos hYY_pos).ne']
      rw [this, Real.sqrt_one]
    have hU_P : ⟪P, U_v⟫ = 0 := by
      dsimp only [U_v]; rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hPY_eq, hPP_eq]
      field_simp [hp_pos.ne']; ring
    have hq_U : ⟪q_vec, U_v⟫ = ((1 - nu) * (Ln / pn) + f * Dn * w / pn) * √YY / √(Ln / pn) := by
      dsimp only [q_vec]; rw [inner_sub_left, real_inner_smul_left, hU_P, mul_zero, sub_zero]
      have hXP : ⟪X, P⟫ = (f * Dn + nu * w) * YY := by
        rw [hX_BH, hH_eq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hBH_eq, hBY, hYH, show ⟪Y, Y⟫ = YY from rfl]; ring
      have hYY_U : ⟪Y, Y - (w / pn) • P⟫ = (Ln / pn) * YY := by
        rw [inner_sub_right, real_inner_smul_right, hYP_eq, show ⟪Y, Y⟫ = YY from rfl, hp_def]
        field_simp [hp_pos.ne']; ring
      have hXU : ⟪X, Y - (w / pn) • P⟫ = (nu * (Ln / pn) - f * Dn * w / pn) * YY := by
        rw [inner_sub_right, real_inner_smul_right, hXY_eq, hXP, hp_def]
        field_simp [hp_pos.ne']; ring
      dsimp only [U_v]
      rw [real_inner_smul_right, inner_sub_left, hYY_U, hXU]
      field_simp [hsLp_pos.ne', hsY_pos.ne']
      rw [Real.sq_sqrt hYY_pos.le]; ring
    have hcs : ⟪q_vec, U_v⟫ ≤ √⟪q_vec, q_vec⟫ := by
      have := real_inner_le_norm q_vec U_v
      rwa [norm_eq_sqrt_real_inner, hU_norm, mul_one] at this
    have hlb1 : ρ0 * √YY ≤ ((1 - nu) * (Ln / pn) + f * Dn * w / pn) * √YY / √(Ln / pn) := by
      have hL_p_lb : 1 / (1 + τ_of a b h c e k s / M) ≤ Ln / pn := by
        have hd1 : 0 < 1 + τ_of a b h c e k s / M := by
          have : 0 ≤ τ_of a b h c e k s / M := div_nonneg hτ_nn hM_pos.le; linarith
        rw [div_le_div_iff₀ hd1 hp_pos]
        have hw2_L : w ^ 2 ≤ τ_of a b h c e k s / M * Ln := by
          have h1' : w ^ 2 ≤ τ_of a b h c e k s * Dn := (div_le_iff₀ hD_pos).mp hw2_D_le_τ
          have h2' : Dn ≤ Ln / M := by rw [le_div_iff₀ hM_pos]; linarith only [hMD_le_L]
          have := mul_le_mul_of_nonneg_left h2' hτ_nn
          have : τ_of a b h c e k s * (Ln / M) = τ_of a b h c e k s / M * Ln := by ring
          linarith only [h1', ‹τ_of a b h c e k s * Dn ≤ τ_of a b h c e k s * (Ln / M)›, this]
        rw [hp_def]; linarith only [hw2_L]
      have hs_lb : 1 / √(1 + τ_of a b h c e k s / M) ≤ √(Ln / pn) := by
        have := Real.sqrt_le_sqrt hL_p_lb
        rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at this
      have hterm_nn : 0 ≤ f * Dn * w / pn := div_nonneg (mul_nonneg (mul_nonneg hf_pos.le hD_pos.le) hw_pos.le) hp_pos.le
      have h1_nu : 1 - νp_of a b s t ≤ 1 - nu := by linarith only [hν_ub]
      calc ρ0 * √YY = (1 - νp_of a b s t) * (1 / √(1 + τ_of a b h c e k s / M)) * √YY := by
              dsimp only [ρ0, ρ0_of]; ring
        _ ≤ (1 - nu) * √(Ln / pn) * √YY :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h1_nu hs_lb (by positivity) (by linarith only [h1νp_pos, h1_nu]))
                hsY_pos.le
        _ = (1 - nu) * (Ln / pn) * √YY / √(Ln / pn) := by
              rw [show (1 - nu) * (Ln / pn) * √YY / √(Ln / pn) =
                  (1 - nu) * ((Ln / pn) / √(Ln / pn)) * √YY by ring]
              rw [show (Ln / pn) / √(Ln / pn) = √(Ln / pn) by
                rw [div_eq_iff hsLp_pos.ne', Real.mul_self_sqrt hL_p_pos.le]]
        _ ≤ ((1 - nu) * (Ln / pn) + f * Dn * w / pn) * √YY / √(Ln / pn) := by
              apply div_le_div_of_nonneg_right _ hsLp_pos.le
              exact mul_le_mul_of_nonneg_right (by linarith only [hterm_nn]) hsY_pos.le
    rw [Real.sqrt_div real_inner_self_nonneg YY, le_div_iff₀ hsY_pos]
    exact le_trans hlb1 (by rw [← hq_U]; exact hcs)
  -- (17): outer extent bound E₀
  have hP0_pos : 0 < P0_of a b h c e k s t := by
    dsimp only [P0_of, rm_of]
    have : 0 < (1 - t) / S_of c k s := div_pos (by linarith only [ht1]) hS_pos
    have : 0 ≤ δ_of a b h c e k / h := div_nonneg hδ_nn hh.le
    nlinarith only [hM_pos, he, ‹0 < (1 - t) / S_of c k s›, ‹0 ≤ δ_of a b h c e k / h›]
  have hE0_ge1 : 1 ≤ E0 := by
    dsimp only [E0, E0_of]
    have h1' : 0 ≤ max (-qm_of a b h c e k) 0 / P0_of a b h c e k s t :=
      div_nonneg (le_max_right _ _) hP0_pos.le
    have h2' : 0 ≤ max (qp_of c e k s t / P0_of a b h c e k s t - 1) 0 := le_max_right _ _
    linarith only [h1', h2']
  have hE_bd : max 1 (qn / pn) - min 0 (qn / pn) ≤ E0 := by
    have hq_eq : qn = w - f * (dn - e * w) := by
      have hFP_raw : ⟪F, P⟫ = g * ⟪X, P⟫ + e * w * YY := by
        dsimp only [F]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]; ring
      have hXP : ⟪X, P⟫ = (dn - e * w) * YY / g := by
        rw [hFP_eq] at hFP_raw; field_simp [hg_ne]; linarith
      dsimp only [qn]; rw [inner_sub_left, hYP_eq, hXP]
      dsimp only [f, f_of, g]; field_simp [hYY_ne, hg_ne]
    have hqm_le : qm_of a b h c e k * w ≤ qn := by
      rw [hq_eq]; dsimp only [qm_of]
      have := mul_le_mul_of_nonneg_left hrp_ge hf_pos.le; linarith only [this]
    have hqp_ge : qn ≤ qp_of c e k s t * w := by
      rw [hq_eq]; dsimp only [qp_of]
      have := mul_le_mul_of_nonneg_left hrm_le hf_pos.le; linarith only [this]
    have hp_ge : P0_of a b h c e k s t * w ≤ pn := by
      have := mul_le_mul_of_nonneg_left hrm_le hM_pos.le
      dsimp only [P0_of]; linarith only [hEP_sc, this]
    have hneg_bd : -min 0 (qn / pn) ≤ max (-qm_of a b h c e k) 0 / P0_of a b h c e k s t := by
      rw [show -min 0 (qn / pn) = max (-(qn / pn)) 0 by rw [← max_neg_neg, neg_zero, max_comm]]
      refine max_le ?_ (div_nonneg (le_max_right _ _) hP0_pos.le)
      have h1' : -(qn / pn) ≤ max (-qm_of a b h c e k) 0 * w / pn := by
        rw [show -(qn / pn) = -qn / pn by ring]
        apply div_le_div_of_nonneg_right _ hp_pos.le
        exact le_trans (by linarith only [hqm_le]) (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le)
      have h2' : max (-qm_of a b h c e k) 0 * w / pn ≤ max (-qm_of a b h c e k) 0 / P0_of a b h c e k s t := by
        rw [div_le_div_iff₀ hp_pos hP0_pos]
        have := mul_le_mul_of_nonneg_left hp_ge (le_max_right (-qm_of a b h c e k) 0)
        linarith only [this]
      exact le_trans h1' h2'
    have hpos_bd : max 1 (qn / pn) - 1 ≤ max (qp_of c e k s t / P0_of a b h c e k s t - 1) 0 := by
      rcases le_or_gt (qn / pn) 1 with hle | hgt
      · rw [max_eq_left hle, sub_self]; exact le_max_right _ _
      · rw [max_eq_right hgt.le]
        have hqp_pos : 0 < qp_of c e k s t := by
          have : 0 < qn := by
            have h1' : 1 * pn < qn / pn * pn := mul_lt_mul_of_pos_right hgt hp_pos
            rw [div_mul_cancel₀ _ hp_pos.ne', one_mul] at h1'
            exact lt_trans hp_pos h1'
          exact pos_of_mul_pos_left (lt_of_lt_of_le this hqp_ge) hw_pos.le
        have h1' : qn / pn ≤ qp_of c e k s t / P0_of a b h c e k s t := by
          have hqp_bd : qn / pn ≤ qp_of c e k s t * w / pn := div_le_div_of_nonneg_right hqp_ge hp_pos.le
          have hstep : qp_of c e k s t * w / pn ≤ qp_of c e k s t / P0_of a b h c e k s t := by
            rw [div_le_div_iff₀ hp_pos hP0_pos]
            have := mul_le_mul_of_nonneg_left hp_ge hqp_pos.le
            linarith only [this]
          exact le_trans hqp_bd hstep
        exact le_trans (by linarith only [h1']) (le_max_left _ _)
    dsimp only [E0, E0_of]; linarith only [hneg_bd, hpos_bd]
  -- (12) + (18): both `ym ≤ yp` and `¬ NeedlePhi`
  refine ⟨le_trans hym_le hy_le_yp, ?_⟩
  intro hPhi
  have hB1_eq : B1 = (E0 / ρ0 * μ_fac) ^ 2 := by
    dsimp only [B1, B1_of, E0, ρ0, μ_fac]
    rw [mul_pow, div_pow, Real.sq_sqrt hmu2_nn]
  have hB1_nn : 0 ≤ B1 := by rw [hB1_eq]; positivity
  have hsum_lt1 : √A0 + √B1 < 1 := sqrt_add_sqrt_lt_one hA0_nn hB1_nn hPhi.1 hPhi.2
  have hsqrt_B1 : √B1 = E0 / ρ0 * μ_fac := by
    rw [hB1_eq, Real.sqrt_sq (mul_nonneg (div_nonneg (by linarith only [hE0_ge1]) hρ0_pos.le) (Real.sqrt_nonneg _))]
  have hgap_n : √A0 * ρ0 + μ_fac * E0 < ρ0 := by
    rw [hsqrt_B1] at hsum_lt1
    have := mul_lt_mul_of_pos_right hsum_lt1 hρ0_pos
    have hr : (E0 / ρ0 * μ_fac) * ρ0 = μ_fac * E0 := by field_simp [hρ0_pos.ne']
    linarith only [this, hr]
  -- Apply boxApplies_of_needle_gram → isRupert_of_boxApplies → contradiction!
  have hBA : BoxApplies (univ.image x) :=
    boxApplies_of_needle_gram N LtN hh.le hh1 hk hg_pos
      (lam := lam) (μ_fac := μ_fac) (w_fac := √A0) (ρ_lo := ρ0) (E_fac := E0)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hρ0_pos hE0_ge1
      hYY_pos hNn_pos hD_pos hp_pos
      hQ_bd hμ_bd hρ_bd hE_bd hgap_n
  exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hBA)

/-- **Step 3 (`wallNeedle_of`)**: proves `WallNeedleN` from `Q58`/`Q64` antecedents via
    `CoreRows.CoreRowsN` + `WallGN.CP_nonpos` → `needle_scalar` → `inner_length_bound` →
    outer bounds (16)–(17) → `boxApplies_of_needle_gram` → `Minimality.isRupert_of_boxApplies`. -/
theorem wallNeedle_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N) :
    WallNeedleN N := fun hs hq hJ htcse hm1ne hG =>
  (needle_core_of N hN hD ht hMH hA hOS hCR hs hq hJ htcse hm1ne hG).2

/-- **`wallNeedleRow_of`** (`HT494a`, `A191` `(12)`): under `Guards`, `yp < ym` is impossible. -/
theorem wallNeedleRow_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N)
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (htcse : N.t * -N.a2 ≠ N.s * -N.b2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hG : Guards (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t) :
    ¬ (yp_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t <
       ym_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s) :=
  not_lt_of_ge (needle_core_of N hN hD ht hMH hA hOS hCR hs hq hJ htcse hm1ne hG).1

/-! ## Unconditional wall `WallNeedle2N` via `guards_of_walls` (`A192` §1, `HT494a`) -/

/-- **`guards_of_walls`** (`A192` §1): derives every conjunct of `Guards` (`A191` `(3)`)
    from the landed Q66 scalar walls on the main side, off the two ties. -/
theorem guards_of_walls {a b h c e k s t : ℝ}
    (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (ht : t < 1)
    (hs : 1 < s) (hq : a * (1 - k) - c * (1 - h) < 0)
    (hGN : 0 < t * (c - k) - (s - 1) * e ∧ h * s < a)
    (hδ_pos : 0 < 1 - b - (a - h) / (1 + c - k) * e)
    (hK2S : h < k * a - h * c ∧ (k < 1 → k * b + h * e < k * a - h * c ∧ c < a))
    (hSZS : 1 ≤ k → k * a - h * c < h * s)
    (hFar : 1 ≤ k →
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
        (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))
    (h_t_lt_Me : 1 ≤ k → t < M_of a h c k * e) :
    Guards a b h c e k s t := by
  have ha : 0 < a := H.ha
  have hb : 0 < b := H.hb
  have hc : 0 < c := H.hc
  have he : 0 < e := H.he
  have hh : 0 < h := H.hh
  have hk : 0 < k := H.hk
  have hs_pos : 0 < s := H.hs
  have ht_pos : 0 < t := H.ht
  have hhk : h < k := Edge34.hk_of H h1 hq
  -- c > k and g > 1 from WallGNN
  have hck_pos : 0 < c - k := by
    have : 0 < (s - 1) * e := mul_pos (by linarith only [hs]) he
    have : 0 < t * (c - k) := by linarith only [hGN.1, this]
    exact pos_of_mul_pos_right this ht_pos.le
  set g := g_of c k
  have hg1 : 1 < g := by dsimp only [g, g_of]; linarith only [hck_pos]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hg_ne : g_of c k ≠ 0 := hg_pos.ne'
  -- J > 0 from t(c - k) > (s - 1)e and t > 0
  have hJ_pos : 0 < J_of c e k s t := by
    dsimp only [J_of, σ_of, S_of, f_of]
    have h1' : (s - 1) * e < t * g := by
      dsimp only [g, g_of]; linarith only [hGN.1, ht_pos]
    have h2' : (s / g_of c k - 1 / g_of c k) * e = (s - 1) * e / g_of c k := by ring
    rw [h2', sub_pos, div_lt_iff₀ hg_pos]
    exact h1'
  -- σ < M from a > h * s
  have hσM : σ_of c k s < M_of a h c k := by
    dsimp only [σ_of, S_of, f_of, M_of, m_of]
    have h1' : (s - 1) * h < a - h := by linarith only [hGN.2]
    have h2' : s / g_of c k - 1 / g_of c k = (s - 1) / g_of c k := by ring
    rw [h2', div_div, div_lt_div_iff₀ hg_pos (mul_pos hg_pos hh)]
    nlinarith only [h1', hg_pos]
  -- 1 < k * M from K > h (since K/h = 1 + g(kM - 1))
  have hkM : 1 < k * M_of a h c k := by
    have hK_eq : k * a - h * c = h * (1 + g * (k * M_of a h c k - 1)) := by
      dsimp only [M_of, m_of, g]; field_simp [hh.ne', hg_ne]; dsimp only [g_of]; ring
    have : 0 < h * (g * (k * M_of a h c k - 1)) := by linarith only [hK2S.1, hK_eq]
    have : 0 < k * M_of a h c k - 1 := pos_of_mul_pos_right (pos_of_mul_pos_right this hh.le) hg_pos.le
    linarith only [this]
  -- δ ≥ 0 from hδ_pos
  have hδ_nn : 0 ≤ δ_of a b h c e k := by
    dsimp only [δ_of, m_of, g_of]; linarith only [hδ_pos]
  -- b < a: split on k < 1 vs 1 ≤ k (A192 §1 (3)–(4))
  have hba : b < a := by
    rcases lt_or_ge k 1 with hk1 | hkge
    · obtain ⟨hHK, hca⟩ := hK2S.2 hk1
      have h1' : k * b < k * a := by
        have hhe : 0 < h * e := mul_pos hh he
        have hhc : 0 < h * c := mul_pos hh hc
        linarith only [hHK, hhe, hhc]
      exact lt_of_mul_lt_mul_left h1' hk.le
    · -- A192 (4): D0 = (a-h)/h, Z0 = K/h < s, L = a/h - Z0 > M, kL > kM > 1
      set D0 := (a - h) / h
      set K := k * a - h * c
      set L := (h * c + a * (1 - k)) / h
      have hD0_eq : D0 = g * M_of a h c k := by
        dsimp only [D0, M_of, m_of, g]; field_simp [hh.ne', hg_ne]
      have hL_gt_M : M_of a h c k < L := by
        have hK_lt_hs : K < h * s := hSZS hkge
        have hL_eq : L = a / h - K / h := by dsimp only [L, K]; field_simp [hh.ne']; ring
        have h2' : K / h < s := by rw [div_lt_iff₀ hh]; linarith only [hK_lt_hs]
        have h3' : a / h - s < L := by linarith only [hL_eq, h2']
        -- (s-1)*e < t*(g-1) < M*e*(g-1)  =>  s - 1 < M*(g - 1)  =>  a/h - s = 1 + g*M - s > M
        have hsm1 : s - 1 < M_of a h c k * (g - 1) := by
          have h1'' : (s - 1) * e < t * (g - 1) := by dsimp only [g, g_of]; linarith only [hGN.1]
          have h2'' : t * (g - 1) < (M_of a h c k * e) * (g - 1) :=
            mul_lt_mul_of_pos_right (h_t_lt_Me hkge) (by linarith only [hg1])
          have h3'' : (s - 1) * e < (M_of a h c k * (g - 1)) * e := by linarith only [h1'', h2'']
          exact lt_of_mul_lt_mul_right h3'' he.le
        have h4' : M_of a h c k < a / h - s := by
          have hah : a / h = 1 + g * M_of a h c k := by
            dsimp only [M_of, m_of, g]; field_simp [hh.ne', hg_ne]; ring
          linarith only [hah, hsm1]
        linarith only [h3', h4']
      have hkL_gt1 : 1 < k * L := by
        have := mul_lt_mul_of_pos_left hL_gt_M hk
        linarith only [this, hkM]
      have hfar := hFar hkge
      -- Exact identities from A192 §1:
      have hL_pos : 0 < L := lt_trans (by
        have := mul_pos hk (by
          have : 0 < M_of a h c k := pos_of_mul_pos_right (lt_trans zero_lt_one hkM) hk.le
          exact this)
        exact pos_of_mul_pos_right (lt_trans zero_lt_one hkM) hk.le) hL_gt_M
      have hD0_pos : 0 < D0 := by
        rw [hD0_eq]
        exact mul_pos hg_pos (pos_of_mul_pos_right (lt_trans zero_lt_one hkM) hk.le)
      have hLHS_id : (g * (k * b + h * e) + e * K) / h =
          g * k * b / h + e * (k * D0 + 1) := by
        dsimp only [K, D0, g, g_of]; field_simp [hh.ne']; ring
      have hRHS_id : (g * (h * (1 + e) - k * (1 - b)) + e * K) / h =
          g + e - g * k * δ_of a b h c e k / h := by
        dsimp only [δ_of, m_of, K, g]; field_simp [hh.ne', hg_ne]; dsimp only [g_of]; ring
      have hdiv : ((g * (k * b + h * e) + e * K) / h) * L ≤
          D0 * ((g * (h * (1 + e) - k * (1 - b)) + e * K) / h) := by
        have h1' : ((1 + c - k) * (k * b + h * e) + e * K) * (h * c + a * (1 - k)) / h ^ 2 ≤
            (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * K) / h ^ 2 :=
          div_le_div_of_nonneg_right hfar (sq_pos_of_pos hh).le
        have hL_eq : (g * (k * b + h * e) + e * K) * (h * c + a * (1 - k)) / h ^ 2 =
            ((g * (k * b + h * e) + e * K) / h) * L := by dsimp only [L]; ring
        have hR_eq : (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * K) / h ^ 2 =
            D0 * ((g * (h * (1 + e) - k * (1 - b)) + e * K) / h) := by dsimp only [D0]; ring
        rw [← hL_eq, ← hR_eq]; exact h1'
      have hkey : g * k * L * b / h ≤ g * D0 + e * (D0 - L * (k * D0 + 1)) - g * k * D0 * δ_of a b h c e k / h := by
        rw [hLHS_id, hRHS_id] at hdiv; linear_combination hdiv
      have hneg_e : D0 - L * (k * D0 + 1) < 0 := by
        have : 1 * D0 < (k * L) * D0 := mul_lt_mul_of_pos_right hkL_gt1 hD0_pos
        linarith only [this, hL_pos]
      have hδ_term : 0 ≤ g * k * D0 * δ_of a b h c e k / h :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg_pos.le hk.le) hD0_pos.le) hδ_nn) hh.le
      have hbd : g * k * L * b / h < g * D0 := by
        nlinarith only [hkey, he, hneg_e, hδ_term]
      have hbh : b / h < D0 := by
        have h1' : g * (k * L * (b / h)) < g * D0 := by
          have : g * (k * L * (b / h)) = g * k * L * b / h := by ring
          linarith only [hbd, this]
        have h2' : k * L * (b / h) < D0 := lt_of_mul_lt_mul_left h1' hg_pos.le
        have h3' : 1 * (b / h) < k * L * (b / h) := mul_lt_mul_of_pos_right hkL_gt1 (div_pos hb hh)
        linarith only [h2', h3']
      have : b < a - h := by
        dsimp only [D0] at hbh; rwa [div_lt_div_iff_of_pos_right hh] at hbh
      linarith only [this, hh]
  exact ⟨ha, hb, hc, he, hh, hk, hs_pos, ht_pos, hs, ht, hg1, h1, hhk, hδ_nn, hJ_pos, hσM, hkM, hba⟩

/-- **Unconditional parametric needle-region wall (`WallNeedle2N`, `HT494a`)**:
    Main side, off the two ties → `¬ NeedlePhi ∧ ¬ (yp < ym)`. -/
def WallNeedle2N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    ¬ NeedlePhi (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t ∧
    ¬ (yp_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t <
       ym_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s)

/-- **`wallNeedle2_of`**: closes `WallNeedle2N` using `guards_of_walls` + `needle_core_of`. -/
theorem wallNeedle2_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (h_t_lt_Me : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.t < M_of (-N.a0) N.h0 (-N.a2) N.h2 * -N.b2) :
    WallNeedle2N N := by
  intro hs hq hJ htcse hm1ne
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hG := guards_of_walls H h1 ht hs hq (hGN hs hq hJ)
    (hδ_of hs hq hJ htcse hm1ne) (hK2S hs hq hJ htcse hm1ne)
    (hSZS hs hq hJ htcse hm1ne) (hFar hs hq hJ htcse hm1ne)
    (h_t_lt_Me hs hq hJ htcse hm1ne)
  have ⟨hym, hphi⟩ := needle_core_of N hN hD ht hMH hA hOS hCR hs hq hJ htcse hm1ne hG
  exact ⟨hphi, not_lt_of_ge hym⟩

/-! ## `HT496a`: discharging `1 ≤ k → t < M * e` via `BranchK1.WallBranchK1N` -/

/-- Scalar core of `HT496a`: `t + (s - 1) ν ≤ w ≤ M (g ν + e)`, `s - 1 < g M`, `ν < 0` → `t < M e`. -/
lemma t_lt_Me_scalar {t s g M e ν w : ℝ}
    (h1 : t + (s - 1) * ν ≤ w)
    (h2 : w ≤ M * (g * ν + e))
    (h3 : s - 1 < g * M)
    (hν : ν < 0) :
    t < M * e := by
  have h4 : t - M * e ≤ (g * M - (s - 1)) * ν := by linarith only [h1, h2]
  have h5 : (g * M - (s - 1)) * ν < 0 := mul_neg_of_pos_of_neg (by linarith only [h3]) hν
  linarith only [h4, h5]

/-- **`t_lt_Me_of_branchK1`**: discharges `wallNeedle2_of`'s `h_t_lt_Me` guard from
`BranchK1.WallBranchK1N`, `WallA185.WallGNN`, and `CoreRows.CoreRowsN`. -/
theorem t_lt_Me_of_branchK1 {x : Fin 7 → ℝ³} (N : NF29 x) (hD : StageGDomain N)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hBK1 : BranchK1.WallBranchK1N N) :
    1 < N.s →
    -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
    -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    1 ≤ N.h2 →
      N.t < M_of (-N.a0) N.h0 (-N.a2) N.h2 * -N.b2 := by
  intro hs hq hJ htcse hm1ne hk1
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have hGN' := hGN hs hq hJ
  have hhs_a : h * s < a := hGN'.2
  have hnu_raw : ⟪x 4 - x 1, x 5 - x 1⟫ < 0 := hBK1 hs hq hJ htcse hm1ne hk1
  obtain ⟨hYT_raw, hUY_raw, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hCR hs hq hJ htcse hm1ne
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set X : ℝ³ := x 4 - x 1; set Y : ℝ³ := x 5 - x 1; set Z : ℝ³ := x 3 - x 1
  set YY := ⟪Y, Y⟫
  set ν := ⟪X, Y⟫ / YY
  set v := ⟪Z, Y⟫ / YY
  set w := v - ν
  have hν_neg : ν < 0 := div_neg_of_neg_of_pos hnu_raw hYY_pos
  have hg_pos : 0 < g_of c k := by
    dsimp only [g_of]
    have h1' : 0 < t * (c - k) - (s - 1) * e := hGN'.1
    have h2' : 0 < (s - 1) * e := mul_pos (by linarith only [hs]) H.he
    have h3' : 0 < t * (c - k) := by linarith only [h1', h2']
    have h4' : 0 < c - k := pos_of_mul_pos_right h3' H.ht.le
    linarith only [h4']
  have hUY_sc : t + (s - 1) * ν ≤ w := by
    have eU : x 3 - x 6 = Z - s • X - t • Y := by
      dsimp only [Z, X, Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    rw [eU, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hUY_raw
    have hdiv := div_le_div_of_nonneg_right (by linarith only [hUY_raw] : s * ⟪X, Y⟫ + t * YY ≤ ⟪Z, Y⟫) hYY_pos.le
    have hsimp_l : (s * ⟪X, Y⟫ + t * YY) / YY = s * ν + t := by dsimp only [ν]; field_simp [hYY_pos.ne']
    rw [hsimp_l] at hdiv
    dsimp only [w]; linarith only [hdiv]
  have hYT_sc : w ≤ M_of a h c k * (g_of c k * ν + e) := by
    have hev : ⟪Y, TT x a h c e k⟫ =
        h * g_of c k * ⟪Z, Y⟫ - a * g_of c k * ⟪X, Y⟫ - (a - h) * e * YY := by
      unfold TT; dsimp only [g_of, X, Y, Z]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm (x 5 - x 1) (x 3 - x 1),
          real_inner_comm (x 5 - x 1) (x 4 - x 1)]
      ring
    have hraw : h * g_of c k * ⟪Z, Y⟫ - a * g_of c k * ⟪X, Y⟫ - (a - h) * e * YY ≤ 0 := by
      linarith only [hYT_raw, hev]
    have hdiv : h * g_of c k * v - a * g_of c k * ν - (a - h) * e ≤ 0 := by
      have hd := div_nonpos_of_nonpos_of_nonneg hraw hYY_pos.le
      have hsimp : (h * g_of c k * ⟪Z, Y⟫ - a * g_of c k * ⟪X, Y⟫ - (a - h) * e * YY) / YY =
          h * g_of c k * v - a * g_of c k * ν - (a - h) * e := by
        dsimp only [v, ν]; field_simp [hYY_pos.ne']
      rwa [hsimp] at hd
    have hhg_pos : 0 < h * g_of c k := mul_pos H.hh hg_pos
    have hmul : h * g_of c k * w ≤ h * g_of c k * (M_of a h c k * (g_of c k * ν + e)) := by
      have heq : h * g_of c k * (M_of a h c k * (g_of c k * ν + e)) =
          (a - h) * (g_of c k * ν + e) := by
        dsimp only [M_of, m_of]; field_simp [H.hh.ne', hg_pos.ne']
      rw [heq]; dsimp only [w]; linarith only [hdiv]
    exact le_of_mul_le_mul_left hmul hhg_pos
  have hgM : s - 1 < g_of c k * M_of a h c k := by
    have heq : g_of c k * M_of a h c k = (a - h) / h := by
      dsimp only [M_of, m_of]; field_simp [hg_pos.ne', H.hh.ne']
    rw [heq, lt_div_iff₀ H.hh]
    linarith only [hhs_a]
  exact t_lt_Me_scalar hUY_sc hYT_sc hgM hν_neg

/-- **Full unconditional `WallNeedle2N` (`HT496a`)**: discharges `h_t_lt_Me` via `BranchK1.WallBranchK1N`,
closing both `k < 1` and `1 ≤ k`. -/
theorem wallNeedle2_full_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hBK1 : BranchK1.WallBranchK1N N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    WallNeedle2N N :=
  wallNeedle2_of N hN hD ht hMH hA hOS hGN hCR hδ_of hK2S hSZS hFar
    (t_lt_Me_of_branchK1 N hD hGN hCR hBK1)

end Minimality.H29.WallNeedle
