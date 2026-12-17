module

public import Minimality.A59
public import Minimality.A46b
public import Minimality.HB

@[expose] public section

set_option autoImplicit false

/-!
# A61: Astra A61 sec. 2 -- the finite K1 shift along the 236 pencil (SKELETON, sorries)

Frame `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `D = x2 - x6 = B - C`; `(p,q,r)`, `(a,b,c)` = obl coordinates of
`x3`, `x4`; `ω = omega3 x` (`q + r - ω p = 1`, `M4.eq3`); `h = (1 - r)/p`.

* 236 pencil `T(Z) = A + (ω + Z) B - Z C = Vk x (1/p) (Z - h)` (`TZ`, `TZ_cap`).
* crossing `zstar = (c - r)/(p - a)`; `zstar - h = -K8/(p (p - a)) >= 0` when `J8 >= 0` (A61 (14)).
* `shift_closer`: lex view `(T(Z), D, A)`, facet pattern `A54.patT4` (up `{0,2,3,6}`, down `{1,4,5,7,8}`), rim `0-1-2-3-4`:
  - `z2 >lex z3`: split, rim `WallEdges.cT4`, base `34` (edge index 3), corner `2`, `σ = det3 A B C`;
  - `z3 <lex z2`, `z1 <lex z3`: split, base `12` (edge index 1), corner `3`, `σ = -det3 A B C` (as `A59.j8b`);
  - `z3 <lex z2`, `z3 <=lex z1`: `LexAny` via `B17.gen_closer` on `k1Rim`, pairs `(4,0),(0,1),(1,2),(4,3),(3,2)`.
* **Sign issue in A61 sec. 2c** (A62 sec. 1a): the "starting depth" `(x3 - x0) . v > 0` was derived with
  `- (1 - q) Z2`, but `(x3 - x0) . v = (p - 1) Z0 + q Z2 + r Z6` with `Z2 <= 0` (the A60 1b slip, `A59.Guard1b`).
  Repair (Astra A62 1a): `W = -footVec x2 x6 x3` (`W . D = 0`), `L = x3 - x0`, `K = L . D`, `λ = footLam`:
  `L . W = s M.W + t N.W > 0` (`R236comp.rs_pos`, Residue236), `L . u = L . W + (1 - λ) K`, `L . v = L . W - λ K`,
  `1 - q < λ < r <= 1` (`U36g.lam_bounds`).  So `K >= 0 -> L.u > 0 -> Depth13 x` and
  `K <= 0 -> L.v > 0 -> Depth13 (x ∘ pi24)` (`start_LW`, `Lu_pos`, `Lv_pos`, `depth13_of_start`).
-/

namespace Minimality.A61

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635

variable {x : Fin 7 → ℝ³}

/-! ## Definitions -/

/-- The 236-pencil view `T(Z) = (1/p) u + (Z - h) D` (`u = x3 - x6`, `D = x2 - x6`, `h = (1 - r)/p`). -/
noncomputable def TZ (x : Fin 7 → ℝ³) (Z : ℝ) : ℝ³ :=
  A58.Vk x (1 / oblX0 x 3) (Z - (1 - oblX6 x 3) / oblX0 x 3)

/-- The determinant crossing `z* = (c - r)/(p - a)` (A61 2a). -/
noncomputable def zstar (x : Fin 7 → ℝ³) : ℝ := (oblX6 x 4 - oblX6 x 3) / (oblX0 x 3 - oblX0 x 4)

/-- A61 (13), divided by `p (p - a) > 0`: the depth row `z0 < z3` at the crossing view. -/
def Depth13 (x : Fin 7 → ℝ³) : Prop := 0 < ⟪x 3 - x 0, TZ x (zstar x)⟫

/-! ## Pure helpers -/

/-- `det3` of three frame combinations. -/
theorem det_frame (A B C : ℝ³) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ) :
    Minimality.det3 (a1 • A + b1 • B + c1 • C) (a2 • A + b2 • B + c2 • C) (a3 • A + b3 • B + c3 • C) =
      (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) *
        Minimality.det3 A B C := by
  -- as `A59.det_cap`
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `det_frame` with the three vectors given by coordinate equations. -/
theorem det_rowF (A B C : ℝ³) {e N w : ℝ³} {a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ}
    (he : e = a1 • A + b1 • B + c1 • C) (hN : N = a2 • A + b2 • B + c2 • C)
    (hw : w = a3 • A + b3 • B + c3 • C) :
    Minimality.det3 e N w =
      (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) *
        Minimality.det3 A B C := by
  subst he hN hw; exact det_frame A B C _ _ _ _ _ _ _ _ _

theorem lex_scale {k a b c : ℝ} (hk : 0 < k) (h : LexPos3 a b c) : LexPos3 (k * a) (k * b) (k * c) := by
  rcases h with h | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact Or.inl (mul_pos hk h)
  · exact Or.inr ⟨by rw [h0, mul_zero], Or.inl (mul_pos hk h1)⟩
  · exact Or.inr ⟨by rw [h0, mul_zero], Or.inr ⟨by rw [h1, mul_zero], mul_pos hk h2⟩⟩

/-- A split row determinant from frame coefficients (`σ = σ0`). -/
theorem lex_rowdet {σ0 s d1 d2 d3 D1 D2 D3 : ℝ} (hσ : σ0 ≠ 0) (e1 : D1 = d1 * σ0) (e2 : D2 = d2 * σ0)
    (e3 : D3 = d3 * σ0) (h : LexPos3 (s * d1) (s * d2) (s * d3)) :
    LexPos3 (σ0 * s * D1) (σ0 * s * D2) (σ0 * s * D3) := by
  subst e1 e2 e3
  have e : ∀ d : ℝ, σ0 * s * (d * σ0) = (σ0 * σ0) * (s * d) := fun d => by ring
  rw [e, e, e]
  exact lex_scale (mul_self_pos.2 hσ) h

/-- Same with `σ = -σ0`. -/
theorem lex_rowdet' {σ0 s d1 d2 d3 D1 D2 D3 : ℝ} (hσ : σ0 ≠ 0) (e1 : D1 = d1 * σ0) (e2 : D2 = d2 * σ0)
    (e3 : D3 = d3 * σ0) (h : LexPos3 (-s * d1) (-s * d2) (-s * d3)) :
    LexPos3 (-σ0 * s * D1) (-σ0 * s * D2) (-σ0 * s * D3) := by
  subst e1 e2 e3
  have e : ∀ d : ℝ, -σ0 * s * (d * σ0) = (σ0 * σ0) * (-s * d) := fun d => by ring
  rw [e, e, e]
  exact lex_scale (mul_self_pos.2 hσ) h

/-- Depth row, `v` below the corner `w`, sign `s = -1`. -/
theorem dep_below {b d e : ℝ³} {v w : Fin 7} (h : LL x b d e v w) :
    LexPos3 (-1 * ⟪x v - x w, b⟫) (-1 * ⟪x v - x w, d⟫) (-1 * ⟪x v - x w, e⟫) := by
  have e' : ∀ y : ℝ³, -1 * ⟪x v - x w, y⟫ = ⟪x w, y⟫ - ⟪x v, y⟫ := fun y => by
    rw [inner_sub_left]; ring
  rw [e', e', e']; exact h

/-- Depth row, `v` above the corner `w`, sign `s = 1`. -/
theorem dep_above {b d e : ℝ³} {v w : Fin 7} (h : LL x b d e w v) :
    LexPos3 (1 * ⟪x v - x w, b⟫) (1 * ⟪x v - x w, d⟫) (1 * ⟪x v - x w, e⟫) := by
  have e' : ∀ y : ℝ³, 1 * ⟪x v - x w, y⟫ = ⟪x v, y⟫ - ⟪x w, y⟫ := fun y => by
    rw [inner_sub_left]; ring
  rw [e', e', e']; exact h

/-- `LexPos3 a`, `¬ LexPos3 b` give `LexPos3 (a - b)` (total lex order; used as `z0 <lex z3 <=lex z1`). -/
theorem lexpos_sub {a1 a2 a3 b1 b2 b3 : ℝ} (h1 : LexPos3 a1 a2 a3) (h2 : ¬ LexPos3 b1 b2 b3) :
    LexPos3 (a1 - b1) (a2 - b2) (a3 - b3) := by
  unfold LexPos3 at *
  have f1 : b1 ≤ 0 := not_lt.1 fun h => h2 (Or.inl h)
  have f2 : b1 = 0 → b2 ≤ 0 := fun e => not_lt.1 fun h => h2 (Or.inr ⟨e, Or.inl h⟩)
  have f3 : b1 = 0 → b2 = 0 → b3 ≤ 0 := fun e e' =>
    not_lt.1 fun h => h2 (Or.inr ⟨e, Or.inr ⟨e', h⟩⟩)
  rcases h1 with h | ⟨h0, h | ⟨h0', h'⟩⟩
  · left; linarith
  · rcases f1.lt_or_eq with hl | hl
    · left; linarith
    · have := f2 hl
      right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · rcases f1.lt_or_eq with hl | hl
    · left; linarith
    · rcases (f2 hl).lt_or_eq with hl2 | hl2
      · right; exact ⟨by linarith, Or.inl (by linarith)⟩
      · have := f3 hl hl2
        right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-! ## Frame facts -/

/-- `T(Z)` in the frame (`M4.eq3`: `q + r - ω p = 1`; `Res236K.x3x6_cap`). -/
theorem TZ_cap (F : S0xFac 9 s0x_S24 x) (Z : ℝ) :
    TZ x Z = (1 : ℝ) • (x 0 - x 1) + (omega3 x + Z) • (x 2 - x 1) + (-Z) • (x 6 - x 1) := by
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  unfold TZ A58.Vk
  rw [x3x6_cap F]
  simp only [capView]
  have hD : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hD]
  unfold omega3
  match_scalars <;> field_simp <;> ring

/-- `T(Z) + P D = Vk x (1/p) (Z - h + P)` (linearity of `Vk` in `P`). -/
theorem TZ_add (Z P : ℝ) :
    TZ x Z + P • (x 2 - x 6) = A58.Vk x (1 / oblX0 x 3) (Z - (1 - oblX6 x 3) / oblX0 x 3 + P) := by
  unfold TZ A58.Vk
  module

theorem inner_TZ (n : ℝ³) (Z : ℝ) :
    ⟪n, TZ x Z⟫ = (1 / oblX0 x 3) * ⟪n, x 3 - x 6⟫ +
      (Z - (1 - oblX6 x 3) / oblX0 x 3) * ⟪n, x 2 - x 6⟫ := by
  unfold TZ A58.Vk
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Facet signs of `T(Z) + P D`, `h <= Z`, `P > 0` (`k1_signs`). -/
theorem TZ_signs (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 ≤ 1) (hω5 : 0 < omega5 x) (Z : ℝ)
    (hZ : (1 - oblX6 x 3) / oblX0 x 3 ≤ Z) (P : ℝ) (hP : 0 < P) :
    0 < ⟪F.N 0, TZ x Z + P • (x 2 - x 6)⟫ ∧ 0 < ⟪F.N 2, TZ x Z + P • (x 2 - x 6)⟫ ∧
      0 < ⟪F.N 6, TZ x Z + P • (x 2 - x 6)⟫ ∧ ⟪F.N 1, TZ x Z + P • (x 2 - x 6)⟫ < 0 ∧
      ⟪F.N 4, TZ x Z + P • (x 2 - x 6)⟫ < 0 ∧ ⟪F.N 8, TZ x Z + P • (x 2 - x 6)⟫ < 0 := by
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have K := k1_signs F hr hω5 (1 / oblX0 x 3) (Z - (1 - oblX6 x 3) / oblX0 x 3 + P)
    (one_div_pos.2 hp).le (by linarith)
  have e := TZ_add (x := x) Z P
  unfold A58.Vk at e
  rw [e]
  exact ⟨K.1, K.2.1, K.2.2.1, K.2.2.2.1, K.2.2.2.2.1, K.2.2.2.2.2.1⟩

/-- Quad relation in obl coordinates (`AxM.lemM` plus the third component). -/
theorem quad_obl (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have H : T24.ResidueRows.Facts (Yf x) s t := T24.ResidueRows.facts_of_fac F hs ht hx3
  have e0 := congrFun H.hx3 0
  have e1 := congrFun H.hx3 1
  have e2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 e2
  have z00 : Yf x 0 0 = 1 := by rw [H.hY0]; rfl
  have z01 : Yf x 0 1 = 0 := by rw [H.hY0]; rfl
  have z02 : Yf x 0 2 = 0 := by rw [H.hY0]; rfl
  rw [z00] at e0
  rw [z01] at e1
  rw [z02] at e2
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, y42⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨y50, y51, y52⟩ := TailK1aClose.yf_obl F 5
  rw [y30, y40, y50] at e0
  rw [y31, y41, y51] at e1
  rw [y32, y42, y52] at e2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `G8 = 1 - b - c + ω a > 0`: strict support of 236 at 4 (`F.neg 7 4`, `Res236K.inner_cap7` on `x4 - x1`). -/
theorem g8_pos (F : S0xFac 9 s0x_S24 x) : 0 < 1 - oblX2 x 4 - oblX6 x 4 + omega3 x * oblX0 x 4 := by
  have h4 := F.neg 7 4 (by decide)
  have h1 := F.neg 7 1 (by decide)
  have h := inner_cap7 F (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
  rw [← hrep' F 4, F.inner_sub] at h
  have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 - oblX2 x 4 - oblX6 x 4 + omega3 x * oblX0 x 4) := by
    linear_combination h
  by_contra hG; push Not at hG
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h1.le hG]

/-- A61 (16): `(p - a) n3(T(Z)) = -G8 n3(B)` at the crossing (`n3(x4 - x3) = 0`: `F.zero 3 3/4`). -/
theorem n3_TZ (F : S0xFac 9 s0x_S24 x) (Z : ℝ)
    (hcross : (oblX0 x 3 - oblX0 x 4) * Z = oblX6 x 4 - oblX6 x 3) :
    (oblX0 x 3 - oblX0 x 4) * ⟪F.N 3, TZ x Z⟫ =
      -(1 - oblX2 x 4 - oblX6 x 4 + omega3 x * oblX0 x 4) * ⟪F.N 3, x 2 - x 1⟫ := by
  have e3 : ⟪F.N 3, x 3 - x 1⟫ = ⟪F.N 3, x 4 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  rw [hrep' F 3, hrep' F 4] at e3
  simp only [capView, inner_add_right, real_inner_smul_right] at e3
  have hq : oblX2 x 3 = omega3 x * oblX0 x 3 + 1 - oblX6 x 3 := by linarith [M4.eq3 F]
  rw [TZ_cap F Z]
  simp only [inner_add_right, real_inner_smul_right]
  linear_combination e3 + (⟪F.N 3, x 2 - x 1⟫ - ⟪F.N 3, x 6 - x 1⟫) * hcross
    - ⟪F.N 3, x 2 - x 1⟫ * hq

/-- `J8 >= 0` gives `K8 <= 0` (`A585.nk_id`, `A585.aqbp_pos`; as in `A59.s_lt_one`). -/
theorem k8_nonpos (F : S0xFac 9 s0x_S24 x) (hJ : 0 ≤ A59.J8 F) : A59.K8 x ≤ 0 := by
  have hk : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hB : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := by
    by_contra h; push Not at h; exact absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ)
  have h1 : 0 ≤ -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) * (-F.f 8 (x 1)) :=
    A585.nk_id F ▸ mul_nonneg (A585.aqbp_pos F).le hB
  unfold A59.K8
  by_contra h; push Not at h; nlinarith [mul_pos h hk]

/-- A61 (14): `p (p - a) (z* - h) = -K8 >= 0`, so `h <= z*`; also `r <= c`. -/
theorem zstar_ge (F : S0xFac 9 s0x_S24 x) (hJ : 0 ≤ A59.J8 F) (hpa : oblX0 x 4 < oblX0 x 3) :
    (1 - oblX6 x 3) / oblX0 x 3 ≤ zstar x := by
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hK := k8_nonpos F hJ
  unfold A59.K8 at hK
  unfold zstar
  rw [div_le_div_iff₀ hp (sub_pos.2 hpa)]
  nlinarith

theorem zstar_cross (hpa : oblX0 x 4 < oblX0 x 3) :
    (oblX0 x 3 - oblX0 x 4) * zstar x = oblX6 x 4 - oblX6 x 3 := by
  unfold zstar; field_simp [(sub_pos.2 hpa).ne']

theorem r_le_c (F : S0xFac 9 s0x_S24 x) (hJ : 0 ≤ A59.J8 F) (hpa : oblX0 x 4 < oblX0 x 3)
    (hr : oblX6 x 3 ≤ 1) : oblX6 x 3 ≤ oblX6 x 4 := by
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr) hp.le
  have h2 : 0 ≤ zstar x := h0.trans (zstar_ge F hJ hpa)
  have h3 := zstar_cross (x := x) hpa
  nlinarith [mul_nonneg (sub_pos.2 hpa).le h2]

/-! ## The finite-shift closer (A61 2b) -/

/-- **The finite-shift closer.**  Lex view `(T(Z), D, A)` with `h <= Z`, `Z` the crossing of `[34, B, T]`.
Hypotheses beyond the K1 data: `n3(T(Z)) > 0`, `[40, B, T(Z)] = c - (1 - a) Z > 0`, and the depth rows
`z0 <lex z2`, `z4 <lex z0`, `z0 <lex z3` (A61 (18)), `(x2 - x3) . D > 0`. -/
theorem shift_closer (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫))
    (Z : ℝ) (hZ : (1 - oblX6 x 3) / oblX0 x 3 ≤ Z) (hpa : oblX0 x 4 < oblX0 x 3)
    (hcross : (oblX0 x 3 - oblX0 x 4) * Z = oblX6 x 4 - oblX6 x 3)
    (h40c : 0 < oblX6 x 4 - (1 - oblX0 x 4) * Z)
    (hn3 : 0 < ⟪F.N 3, TZ x Z⟫)
    (h02 : LL x (TZ x Z) (x 2 - x 6) (x 0 - x 1) 0 2)
    (h40 : LL x (TZ x Z) (x 2 - x 6) (x 0 - x 1) 4 0)
    (h03 : LL x (TZ x Z) (x 2 - x 6) (x 0 - x 1) 0 3)
    (hvD : 0 < ⟪x 2 - x 3, x 2 - x 6⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := Tt.X6_pos (v := 3) (by decide)
  have hZ0 : 0 ≤ Z := le_trans (div_nonneg (sub_nonneg.2 hr) hp.le) hZ
  have hq' : oblX2 x 3 = omega3 x * oblX0 x 3 + 1 - oblX6 x 3 := by linarith [M4.eq3 F]
  have hc' : oblX6 x 4 = oblX6 x 3 + (oblX0 x 3 - oblX0 x 4) * Z := by linarith [hcross]
  have hpa' : 0 < oblX0 x 3 - oblX0 x 4 := sub_pos.2 hpa
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = 1 - oblX2 x 4 - oblX6 x 4 + omega3 x * oblX0 x 4 := ⟨_, rfl⟩
  have hG : 0 < G := by rw [hGd]; exact g8_pos F
  have TS := fun (P : ℝ) (hP : 0 < P) => TZ_signs F hr hω5 Z hZ P hP
  have ex : ∀ (n : ℝ³) (P : ℝ), ⟪n, TZ x Z + P • (x 2 - x 6)⟫ = ⟪n, TZ x Z⟫ + P * ⟪n, x 2 - x 6⟫ := by
    intro n P; rw [inner_add_right, real_inner_smul_right]
  have L0 : LexPos3 ⟪F.N 0, TZ x Z⟫ ⟪F.N 0, x 2 - x 6⟫ ⟪F.N 0, x 0 - x 1⟫ :=
    A59.lex_of_all _ fun P hP => by have := (TS P hP).1; rw [ex] at this; exact this
  have L2 : LexPos3 ⟪F.N 2, TZ x Z⟫ ⟪F.N 2, x 2 - x 6⟫ ⟪F.N 2, x 0 - x 1⟫ :=
    A59.lex_of_all _ fun P hP => by have := (TS P hP).2.1; rw [ex] at this; exact this
  have L6 : LexPos3 ⟪F.N 6, TZ x Z⟫ ⟪F.N 6, x 2 - x 6⟫ ⟪F.N 6, x 0 - x 1⟫ :=
    A59.lex_of_all _ fun P hP => by have := (TS P hP).2.2.1; rw [ex] at this; exact this
  have L3 : LexPos3 ⟪F.N 3, TZ x Z⟫ ⟪F.N 3, x 2 - x 6⟫ ⟪F.N 3, x 0 - x 1⟫ := Or.inl hn3
  have L1 : LexPos3 (-⟪F.N 1, TZ x Z⟫) (-⟪F.N 1, x 2 - x 6⟫) (-⟪F.N 1, x 0 - x 1⟫) :=
    A59.lex_of_all _ fun P hP => by
      have := (TS P hP).2.2.2.1; rw [ex] at this; linarith
  have L4 : LexPos3 (-⟪F.N 4, TZ x Z⟫) (-⟪F.N 4, x 2 - x 6⟫) (-⟪F.N 4, x 0 - x 1⟫) :=
    A59.lex_of_all _ fun P hP => by
      have := (TS P hP).2.2.2.2.1; rw [ex] at this; linarith
  have L8 : LexPos3 (-⟪F.N 8, TZ x Z⟫) (-⟪F.N 8, x 2 - x 6⟫) (-⟪F.N 8, x 0 - x 1⟫) :=
    A59.lex_of_all _ fun P hP => by
      have := (TS P hP).2.2.2.2.2; rw [ex] at this; linarith
  have L5 : LexPos3 (-⟪F.N 5, TZ x Z⟫) (-⟪F.N 5, x 2 - x 6⟫) (-⟪F.N 5, x 0 - x 1⟫) := by
    have h := inner_cap5 F 1 (omega3 x + Z) (-Z)
    simp only [capView] at h
    rw [← TZ_cap F Z] at h
    exact Or.inl (by rw [h]; linarith [F.neg 5 0 (by decide)])
  have n7T : ⟪F.N 7, TZ x Z⟫ = 0 := by
    have h := inner_cap7 F 1 (omega3 x + Z) (-Z)
    simp only [capView] at h
    rw [← TZ_cap F Z] at h
    rw [h]; ring
  have n7D : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have L7 : LexPos3 (-⟪F.N 7, TZ x Z⟫) (-⟪F.N 7, x 2 - x 6⟫) (-⟪F.N 7, x 0 - x 1⟫) :=
    B17.lp_tie2 (by rw [n7T]; simp) (by rw [n7D]; simp) (neg_pos.2 (Res236K.n7_A F hω3))
  have fac : ∀ t : Fin 9, LexPos3 (if A54.patT4 t then ⟪F.N t, TZ x Z⟫ else -⟪F.N t, TZ x Z⟫)
      (if A54.patT4 t then ⟪F.N t, x 2 - x 6⟫ else -⟪F.N t, x 2 - x 6⟫)
      (if A54.patT4 t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
    intro t; fin_cases t
    · simpa [A54.patT4] using L0
    · simpa [A54.patT4] using L1
    · simpa [A54.patT4] using L2
    · simpa [A54.patT4] using L3
    · simpa [A54.patT4] using L4
    · simpa [A54.patT4] using L5
    · simpa [A54.patT4] using L6
    · simpa [A54.patT4] using L7
    · simpa [A54.patT4] using L8
  -- `z1 <lex z2`
  have h12 : LL x (TZ x Z) (x 2 - x 6) (x 0 - x 1) 1 2 := by
    unfold LL LexLt3; dsimp only
    refine A59.lex_of_all _ fun P hP => ?_
    have := k1_depthB F hO hr hrow (1 / oblX0 x 3) (Z - (1 - oblX6 x 3) / oblX0 x 3 + P)
      (one_div_pos.2 hp).le (by linarith)
    have e := TZ_add (x := x) Z P
    unfold A58.Vk at e
    rw [← e] at this
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right] at this
    linarith
  set A := x 0 - x 1 with hA
  set B := x 2 - x 1 with hB
  set C := x 6 - x 1 with hC
  set D := x 2 - x 6 with hD
  set T := TZ x Z with hT
  set σ0 := Minimality.det3 A B C with hσ0
  have hσ : σ0 ≠ 0 := det3_e026_ne F
  have r3 := Res236K.hrep' F 3
  have r4 := Res236K.hrep' F 4
  simp only [capView] at r3 r4
  -- frame coordinates (as `A59.j8b`)
  have vT : T = (1 : ℝ) • A + (omega3 x + Z) • B + (-Z) • C := TZ_cap F Z
  have vD : D = (0 : ℝ) • A + (1 : ℝ) • B + (-1 : ℝ) • C := by rw [hB, hC, hD]; module
  have vA : A = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by module
  have v01 : x 1 - x 0 = (-1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [hA]; module
  have v12 : x 2 - x 1 = (0 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C := by rw [hB]; module
  have v23 : x 3 - x 2 = oblX0 x 3 • A + (oblX2 x 3 - 1) • B + oblX6 x 3 • C := by
    rw [show x 3 - x 2 = (x 3 - x 1) - B by rw [hB]; abel, r3]; module
  have v34 : x 4 - x 3 = (oblX0 x 4 - oblX0 x 3) • A + (oblX2 x 4 - oblX2 x 3) • B +
      (oblX6 x 4 - oblX6 x 3) • C := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, r3, r4]; module
  have v40 : x 0 - x 4 = (1 - oblX0 x 4) • A + (-oblX2 x 4) • B + (-oblX6 x 4) • C := by
    rw [show x 0 - x 4 = A - (x 4 - x 1) by rw [hA]; abel, r4]; module
  by_cases h23 : LL x T D A 2 3
  · /- Case z3 >lex z2: split, rim `cT4`, base `34` (edge 3), corner `2`, σ = σ0. -/
    have h42 : LL x T D A 4 2 := ViewGen.lexLt3_trans h40 h02
    have D01T : Minimality.det3 (x 1 - x 0) (x 4 - x 3) T = (-(G * Z)) * σ0 := by
      rw [det_rowF A B C v01 v34 vT]; simp only [hGd, hc', hq', hσ0]; ring
    have D01D : Minimality.det3 (x 1 - x 0) (x 4 - x 3) D =
        (-(G + omega3 x * (oblX0 x 3 - oblX0 x 4))) * σ0 := by
      rw [det_rowF A B C v01 v34 vD]; simp only [hGd, hc', hq', hσ0]; ring
    have D12T : Minimality.det3 (x 2 - x 1) (x 4 - x 3) T = 0 * σ0 := by
      rw [det_rowF A B C v12 v34 vT]; simp only [hc', hq', hσ0]; ring
    have D12D : Minimality.det3 (x 2 - x 1) (x 4 - x 3) D = (oblX0 x 4 - oblX0 x 3) * σ0 := by
      rw [det_rowF A B C v12 v34 vD]; simp only [hσ0]; ring
    have D23T : Minimality.det3 (x 3 - x 2) (x 4 - x 3) T =
        (G * (oblX0 x 3 * Z + oblX6 x 3)) * σ0 := by
      rw [det_rowF A B C v23 v34 vT]; simp only [hGd, hc', hq', hσ0]; ring
    have D40T : Minimality.det3 (x 0 - x 4) (x 4 - x 3) T =
        (G * ((1 - oblX0 x 4) * Z - oblX6 x 4)) * σ0 := by
      rw [det_rowF A B C v40 v34 vT]; simp only [hGd, hc', hq', hσ0]; ring
    have hpos1 : 0 < G + omega3 x * (oblX0 x 3 - oblX0 x 4) := by
      linarith [mul_pos hω3 hpa']
    have hpZ : 0 < oblX0 x 3 * Z + oblX6 x 3 := by linarith [mul_nonneg hp.le hZ0]
    left
    refine Gen.splitAny_of_lex3 F (by norm_num) WallEdges.cT4 WallEdges.cT4_inj A54.patT4 A54.cT4_ok
      T D A fac 3 2 (by decide) (by decide) σ0 ?_
    intro i hi j hj hjc
    rcases A59.rowsZ3 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact A59.row_of (dep := x 0 - x 2) (e := x 1 - x 0) (N := x 4 - x 3) σ0 (-1) (dep_below h02)
        (lex_rowdet hσ D01T D01D (det_rowF A B C v01 v34 vA)
          (A54.lp_ge (by linarith [mul_nonneg hG.le hZ0]) (by linarith [hpos1])))
    · exact A59.row_of (dep := x 1 - x 2) (e := x 1 - x 0) (N := x 4 - x 3) σ0 (-1) (dep_below h12)
        (lex_rowdet hσ D01T D01D (det_rowF A B C v01 v34 vA)
          (A54.lp_ge (by linarith [mul_nonneg hG.le hZ0]) (by linarith [hpos1])))
    · exact A59.row_of (dep := x 1 - x 2) (e := x 2 - x 1) (N := x 4 - x 3) σ0 (-1) (dep_below h12)
        (lex_rowdet hσ D12T D12D (det_rowF A B C v12 v34 vA)
          (A54.lp_ge (by norm_num) (by linarith)))
    · exact A59.row_of (dep := x 3 - x 2) (e := x 3 - x 2) (N := x 4 - x 3) σ0 1 (dep_above h23)
        (lex_rowdet hσ D23T (det_rowF A B C v23 v34 vD) (det_rowF A B C v23 v34 vA)
          (Or.inl (by linarith [mul_pos hG hpZ])))
    · exact A59.row_of (dep := x 4 - x 2) (e := x 0 - x 4) (N := x 4 - x 3) σ0 (-1) (dep_below h42)
        (lex_rowdet hσ D40T (det_rowF A B C v40 v34 vD) (det_rowF A B C v40 v34 vA)
          (Or.inl (by linarith [mul_pos hG h40c])))
    · exact A59.row_of (dep := x 0 - x 2) (e := x 0 - x 4) (N := x 4 - x 3) σ0 (-1) (dep_below h02)
        (lex_rowdet hσ D40T (det_rowF A B C v40 v34 vD) (det_rowF A B C v40 v34 vA)
          (Or.inl (by linarith [mul_pos hG h40c])))
  · -- `z3 <lex z2`
    have h32 : LL x T D A 3 2 := by
      apply B17.ll_of_le_tie
      · by_contra hlt; push Not at hlt
        exact h23 (Or.inl (by show 0 < ⟪x 3, T⟫ - ⟪x 2, T⟫; linarith))
      · have hv := hvD; rw [inner_sub_left] at hv; linarith
    by_cases h13 : LL x T D A 1 3
    · /- Case z1 <lex z3 <lex z2: split, rim `cT4`, base `12` (edge 1), corner `3`, σ = -σ0. -/
      have h43 : LL x T D A 4 3 := ViewGen.lexLt3_trans h40 h03
      have E01T : Minimality.det3 (x 1 - x 0) B T = Z * σ0 := by
        rw [A59.dB A B C v01 vT]; simp only [hσ0]; ring
      have E01D : Minimality.det3 (x 1 - x 0) B D = 1 * σ0 := by
        rw [A59.dB A B C v01 vD]; simp only [hσ0]; ring
      have E23T : Minimality.det3 (x 3 - x 2) B T = (-(oblX0 x 3 * Z + oblX6 x 3)) * σ0 := by
        rw [A59.dB A B C v23 vT]; simp only [hσ0]; ring
      have E34T : Minimality.det3 (x 4 - x 3) B T = 0 * σ0 := by
        rw [A59.dB A B C v34 vT]; simp only [hc', hσ0]; ring
      have E34D : Minimality.det3 (x 4 - x 3) B D = (oblX0 x 3 - oblX0 x 4) * σ0 := by
        rw [A59.dB A B C v34 vD]; simp only [hσ0]; ring
      have E40T : Minimality.det3 (x 0 - x 4) B T = (oblX6 x 4 - (1 - oblX0 x 4) * Z) * σ0 := by
        rw [A59.dB A B C v40 vT]; simp only [hσ0]; ring
      have hpZ : 0 < oblX0 x 3 * Z + oblX6 x 3 := by linarith [mul_nonneg hp.le hZ0]
      left
      refine Gen.splitAny_of_lex3 F (by norm_num) WallEdges.cT4 WallEdges.cT4_inj A54.patT4 A54.cT4_ok
        T D A fac 1 3 (by decide) (by decide) (-σ0) ?_
      intro i hi j hj hjc
      rcases A54.rowsZ1 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact A59.row_of (dep := x 0 - x 3) (e := x 1 - x 0) (N := B) (-σ0) (-1) (dep_below h03)
          (lex_rowdet' hσ E01T E01D (A59.dB A B C v01 vA)
            (A54.lp_ge (by linarith) (by linarith)))
      · exact A59.row_of (dep := x 1 - x 3) (e := x 1 - x 0) (N := B) (-σ0) (-1) (dep_below h13)
          (lex_rowdet' hσ E01T E01D (A59.dB A B C v01 vA)
            (A54.lp_ge (by linarith) (by linarith)))
      · exact A59.row_of (dep := x 2 - x 3) (e := x 3 - x 2) (N := B) (-σ0) 1 (dep_above h32)
          (lex_rowdet' hσ E23T (A59.dB A B C v23 vD) (A59.dB A B C v23 vA)
            (Or.inl (by linarith)))
      · exact A59.row_of (dep := x 4 - x 3) (e := x 4 - x 3) (N := B) (-σ0) (-1) (dep_below h43)
          (lex_rowdet' hσ E34T E34D (A59.dB A B C v34 vA)
            (A54.lp_ge (by norm_num) (by linarith)))
      · exact A59.row_of (dep := x 4 - x 3) (e := x 0 - x 4) (N := B) (-σ0) (-1) (dep_below h43)
          (lex_rowdet' hσ E40T (A59.dB A B C v40 vD) (A59.dB A B C v40 vA)
            (Or.inl (by linarith)))
      · exact A59.row_of (dep := x 0 - x 3) (e := x 0 - x 4) (N := B) (-σ0) (-1) (dep_below h03)
          (lex_rowdet' hσ E40T (A59.dB A B C v40 vD) (A59.dB A B C v40 vA)
            (Or.inl (by linarith)))
    · /- Case z3 <lex z2, z3 <=lex z1: unimodal rim `k1Rim` (min 4, max 2), LexAny. -/
      right
      have h01 : LL x T D A 0 1 := by
        have h := lexpos_sub (h03 : LexPos3 (⟪x 3, T⟫ - ⟪x 0, T⟫) (⟪x 3, D⟫ - ⟪x 0, D⟫)
          (⟪x 3, A⟫ - ⟪x 0, A⟫)) (h13 : ¬ LexPos3 (⟪x 3, T⟫ - ⟪x 1, T⟫) (⟪x 3, D⟫ - ⟪x 1, D⟫)
          (⟪x 3, A⟫ - ⟪x 1, A⟫))
        have e : ∀ a b c : ℝ, a - b - (a - c) = c - b := fun a b c => by ring
        rw [e, e, e] at h
        exact h
      have h43 : LL x T D A 4 3 := ViewGen.lexLt3_trans h40 h03
      refine gen_closer F k1Rim (by norm_num) k1Rim_inj _ _ k1Rim_cyc T D A ?_ ?_
        [(4, 0), (0, 1), (1, 2), (4, 3), (3, 2)] ?_ (by decide)
      · intro u hu; simp at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [L0, L2, L3, L6]
      · intro u hu; simp at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        exacts [L1, L4, L5, L7, L8]
      · intro pr hpr; simp at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl
        exacts [h40, h01, h12, h43, h32]

/-! ## The bare context, one orientation -/

/-- **Orientation closer**: the A61 (13) closer on the bare `Res236W` context at `Z = z*`. -/
theorem closeA (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hA : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫)
    (hMD : ⟪x 4 - x 0, x 2 - x 6⟫ < 0) (hP4 : P4 x ≤ 0) (hJ : 0 ≤ A59.J8 F)
    (hpa : oblX0 x 4 < oblX0 x 3) (hU : ⟪F.N 3, x 2 - x 1⟫ < 0)
    (h40c : 0 < oblX6 x 4 - (1 - oblX0 x 4) * zstar x) (hD13 : Depth13 x) :
    Gen.SplitAny F ∨ Gen.LexAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hZ := zstar_ge F hJ hpa
  have hcross := zstar_cross (x := x) hpa
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hn3 : 0 < ⟪F.N 3, TZ x (zstar x)⟫ := by
    have h := n3_TZ F (zstar x) hcross
    have hG := g8_pos F
    by_contra hle; push Not at hle
    nlinarith [mul_nonneg (sub_pos.2 hpa).le (neg_nonneg.2 hle), mul_pos hG (neg_pos.2 hU)]
  have h02 : LL x (TZ x (zstar x)) (x 2 - x 6) (x 0 - x 1) 0 2 := by
    have h02' := A59.h02_of F hCR hq hr hA
    have hg : -⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 2 - x 1⟫ + -⟪x 0 - x 1, x 2 - x 1⟫ :=
      (A46b.gram_strict F hCR hq hr).1
    have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hCR.1.2.2
    have hD : 0 < ⟪x 2, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hg hk ⊢; linarith
    apply B17.ll_of_lt
    rw [inner_TZ, inner_TZ]
    nlinarith [mul_pos (one_div_pos.2 hp) (sub_pos.2 h02'), mul_nonneg (sub_nonneg.2 hZ) hD.le]
  have h40 : LL x (TZ x (zstar x)) (x 2 - x 6) (x 0 - x 1) 4 0 := by
    have hP : ⟪x 4, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ := by
      have := hP4; unfold P4 at this; rw [inner_sub_left] at this; linarith
    have hM : ⟪x 4, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
      have := hMD; rw [inner_sub_left] at this; linarith
    apply B17.ll_of_le_tie
    · rw [inner_TZ, inner_TZ]
      nlinarith [mul_nonneg (one_div_pos.2 hp).le (sub_nonneg.2 hP),
        mul_nonneg (sub_nonneg.2 hZ) (sub_nonneg.2 hM.le)]
    · exact hM
  have h03 : LL x (TZ x (zstar x)) (x 2 - x 6) (x 0 - x 1) 0 3 := by
    apply B17.ll_of_lt
    have := hD13; unfold Depth13 at this; rw [inner_sub_left] at this; linarith
  exact shift_closer F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) (zstar x) hZ hpa hcross h40c
    hn3 h02 h40 h03 (A59.hvD_of F hCR hq hr)

/-- `[40, B, T(z*)] > 0` when `a >= 1` (`1 - a <= 0 <= z*`, `c > 0`). -/
theorem h40c_of (F : S0xFac 9 s0x_S24 x) (hJ : 0 ≤ A59.J8 F) (hpa : oblX0 x 4 < oblX0 x 3)
    (hr : oblX6 x 3 ≤ 1) (ha : 1 ≤ oblX0 x 4) : 0 < oblX6 x 4 - (1 - oblX0 x 4) * zstar x := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr) hp.le
  have h2 : 0 ≤ zstar x := h0.trans (zstar_ge F hJ hpa)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) h2]

/-- Starting-depth sufficient condition for (13) (A61's intended route). -/
theorem depth13_of_start (F : S0xFac 9 s0x_S24 x) (hJ : 0 ≤ A59.J8 F) (hpa : oblX0 x 4 < oblX0 x 3)
    (hK : 0 ≤ ⟪x 3 - x 0, x 2 - x 6⟫) (hu : 0 < ⟪x 3 - x 0, x 3 - x 6⟫) : Depth13 x := by
  have hp : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hZ := zstar_ge F hJ hpa
  unfold Depth13
  rw [inner_TZ]
  nlinarith [mul_pos (one_div_pos.2 hp) hu, mul_nonneg (sub_nonneg.2 hZ) hK]

/-! ## A62 1a: the repaired starting depth -/

/-- `L . W > 0`, `W = -footVec x2 x6 x3`: `L = s M + t N` and `M . W, N . W > 0` (`R236comp.rs_pos`). -/
theorem start_LW (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : U36g.Residue236 F) : ⟪x 3 - x 0, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  obtain ⟨r4, r5⟩ := R236comp.rs_pos F hCR hR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have h4 : ⟪x 4 - x 0, footVec (x 2) (x 6) (x 3)⟫ < 0 := by rw [inner_sub_left]; linarith
  have h5 : ⟪x 5 - x 0, footVec (x 2) (x 6) (x 3)⟫ < 0 := by rw [inner_sub_left]; linarith
  rw [hCR.2.2.2.2.2.2.1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_neg_of_pos_of_neg hs h4, mul_neg_of_pos_of_neg ht h5]

/-- A62 (1): `L . u = L . W + (1 - λ) K` (`u = W + (1 - λ) D`, `footVec_eq`), `λ < r <= 1`. -/
theorem Lu_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hK : 0 ≤ ⟪x 3 - x 0, x 2 - x 6⟫) : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hl := (U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)).2
  have e : x 3 - x 6 = -footVec (x 2) (x 6) (x 3) +
      (1 - footLam (x 2) (x 6) (x 3)) • (x 2 - x 6) := by
    rw [footVec_eq]; module
  rw [e, inner_add_right, inner_neg_right, real_inner_smul_right]
  nlinarith [start_LW F hCR hR, mul_nonneg (show 0 ≤ 1 - footLam (x 2) (x 6) (x 3) by linarith) hK]

/-- A62 (1): `L . v = L . W - λ K`, `λ > 1 - q >= 0`. -/
theorem Lv_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hK : ⟪x 3 - x 0, x 2 - x 6⟫ ≤ 0) : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hl := (U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)).1
  have e : x 3 - x 2 = -footVec (x 2) (x 6) (x 3) -
      footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := by
    rw [footVec_eq]; module
  rw [e, inner_sub_right, inner_neg_right, real_inner_smul_right]
  nlinarith [start_LW F hCR hR, mul_nonneg (show 0 ≤ footLam (x 2) (x 6) (x 3) by linarith) (neg_nonneg.2 hK)]

/-! ## Mirror transport -/

theorem obl_m (F : S0xFac 9 s0x_S24 x) (u v : Fin 7) (huv : (x ∘ Sym.pi24) u = x v) :
    oblX0 (x ∘ Sym.pi24) u = oblX0 x v ∧ oblX2 (x ∘ Sym.pi24) u = oblX6 x v ∧
      oblX6 (x ∘ Sym.pi24) u = oblX2 x v := by
  have a := G13Q.yf_pi24_swapQ F u v huv
  have b := TailK1aClose.yf_obl (Sym.sym24 F) u
  have c := TailK1aClose.yf_obl F v
  exact ⟨b.1.symm.trans (a.1.trans c.1), b.2.1.symm.trans (a.2.1.trans c.2.2),
    b.2.2.symm.trans (a.2.2.trans c.2.1)⟩

/-! ## A61 2c: `p > max(a, d)` -/

/-- **A61 2c** (with the A62 1a depth repair): `p > max(a, d)` closes the leaf in either orientation. -/
theorem pgt_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP4 : P4 x ≤ 0) (hP5 : P5 x ≤ 0)
    (hJ : 0 ≤ A59.J8 F) (hJ' : 0 ≤ A59.J8 (Sym.sym24 F)) (hs1 : s < 1) (ht1 : t < 1)
    (hpa : oblX0 x 4 < oblX0 x 3) (hpd : oblX0 x 5 < oblX0 x 3) : False := by
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  have e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ :=
    fun e => hLx (A20Mirror.a20_lexAny_mirror' F hO hHR hq' ho hR.1 hR.2.1 e)
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hLx' : ¬ Gen.LexAny (Sym.sym24 F) := hCR'.2.1.1.2.2.2.1
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  obtain ⟨Q0, Q2, Q6⟩ := quad_obl F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have Tt := M4.type24OfFac F
  have hb0 : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hpd' : oblX0 (x ∘ Sym.pi24) 4 < oblX0 (x ∘ Sym.pi24) 3 := by
    rw [(obl_m F 4 5 rfl).1, (obl_m F 3 3 rfl).1]; exact hpd
  -- (a) `a > 1`, `d > 1`
  have f1 : 0 < t * (oblX0 x 5 - 1) - (1 - s) * (oblX0 x 4 - 1) := by linarith
  have f2 : 0 < s * (oblX0 x 4 - 1) - (1 - t) * (oblX0 x 5 - 1) := by linarith
  have hd1 : 1 < oblX0 x 5 := by
    by_contra h; push Not at h
    linarith [mul_pos hs f1, mul_pos (sub_pos.2 hs1) f2, mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hst).le]
  have ha1 : 1 < oblX0 x 4 := by
    by_contra h; push Not at h
    linarith [mul_nonneg hs.le (sub_nonneg.2 h), mul_pos (sub_pos.2 ht1) (sub_pos.2 hd1)]
  -- (b) `r <= c` (r_le_c) and the mirror `q <= e`
  have hrc : oblX6 x 3 ≤ oblX6 x 4 := r_le_c F hJ hpa hr'
  have hqe : oblX2 x 3 ≤ oblX2 x 5 := by
    have h := r_le_c (Sym.sym24 F) hJ' hpd' (by rw [(obl_m F 3 3 rfl).2.2]; exact hq')
    rw [(obl_m F 3 3 rfl).2.2, (obl_m F 4 5 rfl).2.2] at h
    exact h
  -- (c) `c > f`, `e > b`, so `c e - b f > 0`
  have hcf : oblX6 x 5 < oblX6 x 4 := by
    by_contra h; push Not at h
    linarith [mul_nonneg (sub_pos.2 hs1).le (sub_nonneg.2 h),
      mul_pos (show 0 < t - (1 - s) by linarith) hf0]
  have hbe : oblX2 x 4 < oblX2 x 5 := by
    by_contra h; push Not at h
    linarith [mul_nonneg (sub_pos.2 ht1).le (sub_nonneg.2 h),
      mul_pos (show 0 < s - (1 - t) by linarith) hb0]
  have hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
    linarith [mul_pos hc0 (sub_pos.2 hbe), mul_pos hb0 (sub_pos.2 hcf)]
  -- (d)
  have WB : 0 < (oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5 := by
    have key : t * ((oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5) =
        (oblX0 x 3 - oblX0 x 4) * oblX6 x 4 + (oblX0 x 4 - 1) * (oblX6 x 4 - oblX6 x 3) := by
      linear_combination (-oblX6 x 4) * Q0 + (oblX0 x 4 - 1) * Q6
    by_contra h; push Not at h
    linarith [mul_nonneg ht.le (neg_nonneg.2 h), mul_pos (sub_pos.2 hpa) hc0,
      mul_nonneg (sub_pos.2 ha1).le (sub_nonneg.2 hrc)]
  have WC : 0 < oblX2 x 5 * (oblX0 x 4 - 1) - oblX2 x 4 * (oblX0 x 5 - 1) := by
    have key : s * (oblX2 x 5 * (oblX0 x 4 - 1) - oblX2 x 4 * (oblX0 x 5 - 1)) =
        (oblX0 x 3 - oblX0 x 5) * oblX2 x 5 + (oblX0 x 5 - 1) * (oblX2 x 5 - oblX2 x 3) := by
      linear_combination (-oblX2 x 5) * Q0 + (oblX0 x 5 - 1) * Q2
    by_contra h; push Not at h
    linarith [mul_nonneg hs.le (neg_nonneg.2 h), mul_pos (sub_pos.2 hpd) (hb0.trans hbe),
      mul_nonneg (sub_pos.2 hd1).le (sub_nonneg.2 hqe)]
  -- (e) facet 3 through `x0, x3, x4, x5`
  have hκ : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hnA : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
  have E4 : oblX0 x 4 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ = -F.f 3 (x 1) := by
    have h : ⟪F.N 3, x 4 - x 1⟫ = -F.f 3 (x 1) := by
      rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
    rw [hrep' F 4] at h
    simpa only [capView, inner_add_right, real_inner_smul_right] using h
  have E5 : oblX0 x 5 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ = -F.f 3 (x 1) := by
    have h : ⟪F.N 3, x 5 - x 1⟫ = -F.f 3 (x 1) := by
      rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
    rw [hrep' F 5] at h
    simpa only [capView, inner_add_right, real_inner_smul_right] using h
  have hU : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
    have key : ⟪F.N 3, x 2 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
        -(-F.f 3 (x 1) * ((oblX0 x 5 - 1) * oblX6 x 4 - (oblX0 x 4 - 1) * oblX6 x 5)) := by
      linear_combination oblX6 x 4 * E5 - oblX6 x 5 * E4 -
        (oblX6 x 4 * oblX0 x 5 - oblX0 x 4 * oblX6 x 5) * hnA
    by_contra h; push Not at h
    linarith [mul_nonneg h hΔ.le, mul_pos hκ WB]
  have hV : ⟪F.N 3, x 6 - x 1⟫ < 0 := by
    have key : ⟪F.N 3, x 6 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
        -F.f 3 (x 1) * (oblX2 x 4 * (oblX0 x 5 - 1) - oblX2 x 5 * (oblX0 x 4 - 1)) := by
      linear_combination oblX2 x 5 * E4 - oblX2 x 4 * E5 -
        (oblX2 x 5 * oblX0 x 4 - oblX2 x 4 * oblX0 x 5) * hnA
    by_contra h; push Not at h
    linarith [mul_nonneg h hΔ.le, mul_pos hκ WC]
  -- (f) A62 1a: choose the orientation by the sign of `K = (x3 - x0) . D`
  have hdep : Depth13 x ∨ Depth13 (x ∘ Sym.pi24) := by
    rcases le_total 0 ⟪x 3 - x 0, x 2 - x 6⟫ with hK | hK
    · exact Or.inl (depth13_of_start F hJ hpa hK (Lu_pos F hCR hq hr hR hK))
    · right
      refine depth13_of_start (Sym.sym24 F) hJ' hpd' ?_ ?_
      · show 0 ≤ ⟪x 3 - x 0, x 6 - x 2⟫
        rw [← neg_sub (x 2) (x 6), inner_neg_right]; linarith
      · show 0 < ⟪x 3 - x 0, x 3 - x 2⟫
        exact Lv_pos F hCR hq hr hR hK
  rcases hdep with hD | hD
  · -- main orientation: `A46b.rho_pos` with `HB.hB_of_core`
    have hMD : ⟪x 4 - x 0, x 2 - x 6⟫ < 0 := by
      have := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1; linarith
    rcases closeA F hCR hq hr e3 hMD hP4 hJ hpa hU (h40c_of F hJ hpa hr' ha1.le) hD with h | h
    · exact A48b.noSplit_of_dom F hCR h
    · exact hLx h
  · -- mirror
    have hMD' : ⟪(x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6⟫ < 0 := by
      show ⟪x 5 - x 0, x 6 - x 2⟫ < 0
      have := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
      rw [← neg_sub (x 2) (x 6), inner_neg_right]; linarith
    have hU' : ⟪(Sym.sym24 F).N 3, (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1⟫ < 0 := by
      have : Sym.sig24 3 = 3 := by decide
      show ⟪(Sym.sym24 F).N 3, x 6 - x 1⟫ < 0
      rw [Sym.sym24_N, this]; exact hV
    have hd1' : 1 ≤ oblX0 (x ∘ Sym.pi24) 4 := by rw [(obl_m F 4 5 rfl).1]; exact hd1.le
    have hr'' : oblX6 (x ∘ Sym.pi24) 3 ≤ 1 := by rw [(obl_m F 3 3 rfl).2.2]; exact hq'
    rcases closeA (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) e4 hMD' hP5 hJ' hpd'
        hU' (h40c_of (Sym.sym24 F) hJ' hpd' hr'' hd1') hD with h | h
    · exact A48b.noSplit_of_dom (Sym.sym24 F) hCR' h
    · exact hLx' h

/-! ## The leaf -/

/-- `A59.LeafBRest` with `p <= max(a, d)` added. -/
def LeafBRest' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 →
    0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) → False

theorem leafBRest_of (h : LeafBRest') : A59.LeafBRest := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB
  by_cases hm : oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5)
  · exact h x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm
  · push Not at hm
    have hpa : oblX0 x 4 < oblX0 x 3 := lt_of_le_of_lt (le_max_left _ _) hm
    have hpd : oblX0 x 5 < oblX0 x 3 := lt_of_le_of_lt (le_max_right _ _) hm
    exact pgt_closed F hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hpa hpd

/-! ## Satisfiable instance (A61 3c, `g = 14/75`): scalar shadow of `pgt_closed`'s region

`a = d = 1.05 > 1`, `p = 1.09 > max(a, d)`, `s = t = .9`, `b = f = .04`, `c = e = .94`, `q = r = .882`:
quad rows, `w > 0`, `K8 = p (1 - c) - a (1 - r) < 0` (so `J8 >= 0`), `c >= r`, `G8 > 0`, `s, t < 1 < s + t`. -/
theorem inst_3c :
    let p : ℚ := 109 / 100; let q : ℚ := 882 / 1000; let r : ℚ := 882 / 1000
    let a : ℚ := 105 / 100; let b : ℚ := 4 / 100; let c : ℚ := 94 / 100
    let s : ℚ := 9 / 10; let t : ℚ := 9 / 10; let w : ℚ := (q + r - 1) / p
    p - 1 = s * (a - 1) + t * (a - 1) ∧ q = s * b + t * c ∧ r = s * c + t * b ∧ 0 < w ∧
      p * (1 - c) - a * (1 - r) < 0 ∧ r ≤ c ∧ 0 < 1 - b - c + w * a ∧ a < p ∧ 1 < a ∧ s < 1 ∧
      1 < s + t := by
  norm_num

end Minimality.A61
