module

public import Minimality.RDispatch24
public import Minimality.M4Type24

/-!
# Type 24 Fibre 236 (Task HD)

Metric deformation fixing facet `236` (`x 2, x 3, x 6`) in the frame at `x 1`
(`e0 = x 0 - x 1`, `e2 = x 2 - x 1`, `e6 = x 6 - x 1`):

- `eta236Vec x`: the dual vector to `η = (-ω3, 1, 1)` on `(e0, e2, e6)`, so `eta236 x v = ⟪eta236Vec x, v⟫`
  satisfies `eta236 x e0 = -ω3`, `eta236 x e2 = 1`, `eta236 x e6 = 1`, and vanishes on the `236` arc
  `[x 3 - x 2, x 3 - x 6]`.
- `h236 x v = 1 + ω3 * oblX0 x v - oblX2 x v - oblX6 x v`: heights over facet `236`
  (`h2 = h3 = h6 = 0`, `h1 = 1`, `h0 = 1 + ω3`), with `eta236 x (x i - x j) = h236 x j - h236 x i`.
- Point-form deformation `fibre236 x t v := stretch236 x t (x v)` stretching `ℝ³` by factor `t`
  along the unit normal `u236 x := ‖eta236Vec x‖⁻¹ • eta236Vec x`, corresponding to Gram deformation
  `G_s = G + s η η^T` with `s = sOfT x t := (t^2 - 1) / ‖eta236Vec x‖^2` (`s > -1 / ‖eta236Vec x‖^2`).
- **HD1:** `oblX0/2/6`, `omega3/4/5`, `Delta24`, `CbarIn`, and `S0xFac` are invariant for all `t ≠ 0`;
  depth inner products transform as `⟪x_t i - x_t j, v_t⟫ = ⟪x i - x j, v⟫ + s * (h_j - h_i) * η(v)`.
- **HD2:** Depth letters at any view on the `236` arc are constant along the fibre; `OB1` inequalities
  are affine in `s` with exact admissible interval
  `max(-1 / ‖eta236Vec x‖^2, ⟪e0, e2⟫ / ω3, ⟪e0, e6⟫ / ω3) ≤ s ≤ -⟪e2, e6⟫` (strict at `-1 / ‖eta236Vec x‖^2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Fibre236
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4

variable {x : Fin 7 → ℝ³}

/-! ## Dual functional `eta236` and heights `h236` over facet `236` -/

/-- Dual vector in `ℝ³` representing `η = (-ω3, 1, 1)` on the frame `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`. -/
noncomputable def eta236Vec (x : Fin 7 → ℝ³) : ℝ³ :=
  (det24 x)⁻¹ • ((-(omega3 x)) • cross (x 2 - x 1) (x 6 - x 1) +
    cross (x 6 - x 1) (x 0 - x 1) + cross (x 0 - x 1) (x 2 - x 1))

/-- Linear functional `η(v) = ⟪eta236Vec x, v⟫`. -/
noncomputable def eta236 (x : Fin 7 → ℝ³) (v : ℝ³) : ℝ :=
  ⟪eta236Vec x, v⟫

/-- Height of vertex `v` over facet `236`: `h_v = 1 + ω3 a_v - b_v - c_v`. -/
noncomputable def h236 (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  1 + omega3 x * oblX0 x v - oblX2 x v - oblX6 x v

theorem eta236_basis (hdet : det24 x ≠ 0) :
    eta236 x (x 0 - x 1) = -omega3 x ∧
    eta236 x (x 2 - x 1) = 1 ∧
    eta236 x (x 6 - x 1) = 1 := by
  have hvol : ∀ a b c : ℝ³, ⟪cross a b, c⟫ = vol3 a b c := fun a b c => by
    simp [vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hcyc1 : vol3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) = det24 x := by
    simp only [det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hcyc2 : vol3 (x 6 - x 1) (x 0 - x 1) (x 2 - x 1) = det24 x := by
    simp only [det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hzero : ∀ a b : ℝ³, vol3 a b a = 0 ∧ vol3 a b b = 0 := fun a b => by
    constructor <;> (simp only [vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hzero1 : ∀ a b : ℝ³, vol3 b a a = 0 := fun a b => by
    simp only [vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [eta236, eta236Vec, real_inner_smul_left, inner_add_left, hvol,
      hcyc1, (hzero _ _).1, (hzero _ _).2, mul_zero, add_zero]
    field_simp [hdet]
  · simp only [eta236, eta236Vec, real_inner_smul_left, inner_add_left, hvol,
      hcyc2, (hzero _ _).1, (hzero _ _).2, mul_zero, zero_add, add_zero]
    field_simp [hdet]
  · simp only [eta236, eta236Vec, real_inner_smul_left, inner_add_left, hvol,
      (hzero _ _).1, (hzero _ _).2, mul_zero, zero_add]
    change (det24 x)⁻¹ * det24 x = 1
    exact inv_mul_cancel₀ hdet

theorem eta236Vec_ne_zero (hdet : det24 x ≠ 0) : eta236Vec x ≠ 0 := by
  intro h0
  have h1 := (eta236_basis hdet).2.1
  simp [eta236, h0] at h1

theorem oblX_basis (hdet : det24 x ≠ 0) :
    (oblX0 x 1 = 0 ∧ oblX2 x 1 = 0 ∧ oblX6 x 1 = 0) ∧
    (oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0) ∧
    (oblX0 x 2 = 0 ∧ oblX2 x 2 = 1 ∧ oblX6 x 2 = 0) ∧
    (oblX0 x 6 = 0 ∧ oblX2 x 6 = 0 ∧ oblX6 x 6 = 1) := by
  have hz : ∀ a b : ℝ³, vol3 a b a = 0 ∧ vol3 a b b = 0 ∧ vol3 a a b = 0 ∧
      vol3 0 a b = 0 ∧ vol3 a 0 b = 0 ∧ vol3 a b 0 = 0 := fun a b => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three,
        PiLp.zero_apply, RCLike.inner_apply, conj_trivial]; ring
  have hd : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := rfl
  simp only [oblX0, oblX2, oblX6, sub_self,
    (hz _ _).1, (hz _ _).2.1, (hz _ _).2.2.1, (hz _ _).2.2.2.1, (hz _ _).2.2.2.2.1,
    (hz _ _).2.2.2.2.2, zero_div, hd, div_self hdet, and_self, true_and, and_true]

theorem h236_vals (T : Type24 x) :
    h236 x 1 = 1 ∧ h236 x 0 = 1 + omega3 x ∧ h236 x 2 = 0 ∧ h236 x 6 = 0 ∧ h236 x 3 = 0 := by
  have hb := oblX_basis T.det_ne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h236, hb.1.1, hb.1.2.1, hb.1.2.2]
  · simp [h236, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2]
  · simp [h236, hb.2.2.1.1, hb.2.2.1.2.1, hb.2.2.1.2.2]
  · simp [h236, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
  · simp only [h236]
    linarith [T.eq3]

theorem eta236_diff (T : Type24 x) (i j : Fin 7) :
    eta236 x (x i - x j) = h236 x j - h236 x i := by
  have hb := eta236_basis T.det_ne
  have ri := T.rep i
  have rj := T.rep j
  have hij : x i - x j = (oblX0 x i - oblX0 x j) • (x 0 - x 1) +
      (oblX2 x i - oblX2 x j) • (x 2 - x 1) + (oblX6 x i - oblX6 x j) • (x 6 - x 1) := by
    rw [show x i - x j = (x i - x 1) - (x j - x 1) by abel,
      show x i - x 1 = oblX0 x i • (x 0 - x 1) + oblX2 x i • (x 2 - x 1) +
        oblX6 x i • (x 6 - x 1) by rw [ri]; abel,
      show x j - x 1 = oblX0 x j • (x 0 - x 1) + oblX2 x j • (x 2 - x 1) +
        oblX6 x j • (x 6 - x 1) by rw [rj]; abel]
    module
  rw [hij]
  simp only [eta236, inner_add_right, real_inner_smul_right]
  change (oblX0 x i - oblX0 x j) * eta236 x (x 0 - x 1) +
      (oblX2 x i - oblX2 x j) * eta236 x (x 2 - x 1) +
      (oblX6 x i - oblX6 x j) * eta236 x (x 6 - x 1) = h236 x j - h236 x i
  rw [hb.1, hb.2.1, hb.2.2]
  simp only [h236]
  ring

theorem eta236_arc236 (T : Type24 x) (l : ℝ) :
    eta236 x ((1 - l) • (x 3 - x 2) + l • (x 3 - x 6)) = 0 := by
  have hv := h236_vals T
  have h32 := eta236_diff T 3 2
  have h36 := eta236_diff T 3 6
  rw [hv.2.2.1, hv.2.2.2.2, sub_zero] at h32
  rw [hv.2.2.2.1, hv.2.2.2.2, sub_zero] at h36
  simp only [eta236, inner_add_right, real_inner_smul_right]
  change (1 - l) * eta236 x (x 3 - x 2) + l * eta236 x (x 3 - x 6) = 0
  rw [h32, h36]
  ring

/-! ## Point-form deformation `stretch236` and `fibre236` -/

/-- Unit normal to facet `236` in the direction of `eta236Vec x`. -/
noncomputable def u236 (x : Fin 7 → ℝ³) : ℝ³ :=
  ‖eta236Vec x‖⁻¹ • eta236Vec x

theorem u236_inner_self (hdet : det24 x ≠ 0) : ⟪u236 x, u236 x⟫ = 1 := by
  have hne : ‖eta236Vec x‖ ≠ 0 := norm_ne_zero_iff.mpr (eta236Vec_ne_zero hdet)
  rw [u236, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hne]

theorem u236_inner (hdet : det24 x ≠ 0) (v : ℝ³) :
    ⟪u236 x, v⟫ = ‖eta236Vec x‖⁻¹ * eta236 x v := by
  simp [u236, eta236, real_inner_smul_left]

/-- Point-form linear stretch by factor `t` along `u236 x`. -/
noncomputable def stretch236 (x : Fin 7 → ℝ³) (t : ℝ) (y : ℝ³) : ℝ³ :=
  y + (t - 1) • (⟪u236 x, y⟫ • u236 x)

/-- Deformed configuration `x_t` on the `236` fibre. -/
noncomputable def fibre236 (x : Fin 7 → ℝ³) (t : ℝ) : Fin 7 → ℝ³ :=
  fun v => stretch236 x t (x v)

/-- Gram deformation parameter `s` corresponding to stretch factor `t`: `G_s = G + s η η^T`. -/
noncomputable def sOfT (x : Fin 7 → ℝ³) (t : ℝ) : ℝ :=
  (t ^ 2 - 1) / ‖eta236Vec x‖ ^ 2

/-- Stretch factor `t = √(1 + s ‖eta236Vec x‖^2)` corresponding to Gram parameter `s`. -/
noncomputable def tOfS (x : Fin 7 → ℝ³) (s : ℝ) : ℝ :=
  Real.sqrt (1 + s * ‖eta236Vec x‖ ^ 2)

theorem sOfT_tOfS (hdet : det24 x ≠ 0) {s : ℝ} (hs : -1 / ‖eta236Vec x‖ ^ 2 < s) :
    sOfT x (tOfS x s) = s ∧ 0 < tOfS x s := by
  have hnorm : 0 < ‖eta236Vec x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (eta236Vec_ne_zero hdet))
  have hpos : 0 < 1 + s * ‖eta236Vec x‖ ^ 2 := by
    have hmul : (-1 : ℝ) < s * ‖eta236Vec x‖ ^ 2 := by
      have h1 : (-1 / ‖eta236Vec x‖ ^ 2) * ‖eta236Vec x‖ ^ 2 = -1 := by
        rw [div_mul_cancel₀ _ hnorm.ne']
      linarith [mul_lt_mul_of_pos_right hs hnorm]
    linarith
  refine ⟨?_, Real.sqrt_pos.mpr hpos⟩
  simp only [sOfT, tOfS, Real.sq_sqrt hpos.le]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hnorm.ne']

theorem stretch236_sub (x : Fin 7 → ℝ³) (t : ℝ) (y z : ℝ³) :
    stretch236 x t y - stretch236 x t z = stretch236 x t (y - z) := by
  simp only [stretch236, inner_sub_right, smul_sub, sub_smul]
  module

theorem stretch236_add (x : Fin 7 → ℝ³) (t : ℝ) (y z : ℝ³) :
    stretch236 x t y + stretch236 x t z = stretch236 x t (y + z) := by
  simp only [stretch236, inner_add_right, smul_add, add_smul]
  module

theorem stretch236_smul (x : Fin 7 → ℝ³) (t c : ℝ) (y : ℝ³) :
    stretch236 x t (c • y) = c • stretch236 x t y := by
  simp only [stretch236, real_inner_smul_right, smul_add]
  module

theorem stretch236_comp (hdet : det24 x ≠ 0) (t₁ t₂ : ℝ) (y : ℝ³) :
    stretch236 x t₁ (stretch236 x t₂ y) = stretch236 x (t₁ * t₂) y := by
  have hu : ⟪u236 x, u236 x⟫ = 1 := u236_inner_self hdet
  simp only [stretch236, inner_add_right, real_inner_smul_right, hu, mul_one]
  module

/-! ## HD1: Inner product formula and affine/facet invariance -/

theorem stretch236_inner (hdet : det24 x ≠ 0) (t : ℝ) (y z : ℝ³) :
    ⟪stretch236 x t y, stretch236 x t z⟫ = ⟪y, z⟫ + sOfT x t * eta236 x y * eta236 x z := by
  have hu : ⟪u236 x, u236 x⟫ = 1 := u236_inner_self hdet
  have hnorm : ‖eta236Vec x‖ ≠ 0 := norm_ne_zero_iff.mpr (eta236Vec_ne_zero hdet)
  simp only [stretch236, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hu, mul_one]
  have hy1 : ⟪u236 x, y⟫ = ‖eta236Vec x‖⁻¹ * eta236 x y := u236_inner hdet y
  have hy2 : ⟪y, u236 x⟫ = ‖eta236Vec x‖⁻¹ * eta236 x y := by
    rw [real_inner_comm]; exact hy1
  have hz : ⟪u236 x, z⟫ = ‖eta236Vec x‖⁻¹ * eta236 x z := u236_inner hdet z
  rw [hy1, hy2, hz]
  simp only [sOfT]
  field_simp [hnorm]
  ring

theorem fibre236_depth (T : Type24 x) (t : ℝ) (i j : Fin 7) (v : ℝ³) :
    ⟪fibre236 x t i - fibre236 x t j, stretch236 x t v⟫ =
      ⟪x i - x j, v⟫ + sOfT x t * (h236 x j - h236 x i) * eta236 x v := by
  dsimp only [fibre236]
  rw [stretch236_sub, stretch236_inner T.det_ne, eta236_diff T]

theorem fibre236_depth_const_iff (T : Type24 x) (i j : Fin 7) (v : ℝ³)
    {t₁ t₂ : ℝ} (ht1 : 0 < t₁) (ht2 : 0 < t₂) (hne : t₁ ≠ t₂) :
    ⟪fibre236 x t₁ i - fibre236 x t₁ j, stretch236 x t₁ v⟫ =
        ⟪fibre236 x t₂ i - fibre236 x t₂ j, stretch236 x t₂ v⟫ ↔
      h236 x i = h236 x j ∨ eta236 x v = 0 := by
  rw [fibre236_depth T, fibre236_depth T]
  have hnorm : ‖eta236Vec x‖ ≠ 0 := norm_ne_zero_iff.mpr (eta236Vec_ne_zero T.det_ne)
  have hs : sOfT x t₁ ≠ sOfT x t₂ := by
    intro h
    simp only [sOfT] at h
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by
      have := congrArg (· * ‖eta236Vec x‖ ^ 2) h
      field_simp [hnorm] at this
      linarith
    have : t₁ = t₂ := by nlinarith
    exact hne this
  constructor
  · intro h
    have hmul : (sOfT x t₁ - sOfT x t₂) * ((h236 x j - h236 x i) * eta236 x v) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hs
    · rcases mul_eq_zero.mp h0 with hd | he
      · exact Or.inl (sub_eq_zero.mp hd).symm
      · exact Or.inr he
  · rintro (h | h)
    · simp [h]
    · simp [h]

private lemma vol3_stretch (u a b c : ℝ³) (hu : ⟪u, u⟫ = 1) (t : ℝ) :
    vol3 (a + (t - 1) • (⟪u, a⟫ • u)) (b + (t - 1) • (⟪u, b⟫ • u))
      (c + (t - 1) • (⟪u, c⟫ • u)) = t * vol3 a b c := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hu
    linarith
  simp only [vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (t - 1) *
    (a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0) * hu'

theorem fibre236_det24 (hdet : det24 x ≠ 0) (t : ℝ) :
    det24 (fibre236 x t) = t * det24 x := by
  simp only [det24, fibre236, stretch236_sub]
  exact vol3_stretch (u236 x) (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (u236_inner_self hdet) t

theorem fibre236_oblX (hdet : det24 x ≠ 0) {t : ℝ} (ht : t ≠ 0) (v : Fin 7) :
    oblX0 (fibre236 x t) v = oblX0 x v ∧
    oblX2 (fibre236 x t) v = oblX2 x v ∧
    oblX6 (fibre236 x t) v = oblX6 x v := by
  have hdet' : det24 (fibre236 x t) = t * det24 x := fibre236_det24 hdet t
  have hu : ⟪u236 x, u236 x⟫ = 1 := u236_inner_self hdet
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [oblX0, oblX2, oblX6]
    rw [hdet']
    simp only [fibre236, stretch236_sub]
    dsimp only [stretch236]
    rw [vol3_stretch (u236 x) _ _ _ hu t]
    field_simp [ht, hdet]

theorem fibre236_omega_CbarIn (hdet : det24 x ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    omega3 (fibre236 x t) = omega3 x ∧
    omega4 (fibre236 x t) = omega4 x ∧
    omega5 (fibre236 x t) = omega5 x ∧
    Delta24 (fibre236 x t) = Delta24 x ∧
    (CbarIn (fibre236 x t) ↔ CbarIn x) := by
  have h3 := fibre236_oblX hdet ht 3
  have h4 := fibre236_oblX hdet ht 4
  have h5 := fibre236_oblX hdet ht 5
  have hw3 : omega3 (fibre236 x t) = omega3 x := by simp [omega3, h3.1, h3.2.1, h3.2.2]
  have hw4 : omega4 (fibre236 x t) = omega4 x := by simp [omega4, h4.1, h4.2.1, h4.2.2]
  have hw5 : omega5 (fibre236 x t) = omega5 x := by simp [omega5, h5.1, h5.2.1, h5.2.2]
  have hd : Delta24 (fibre236 x t) = Delta24 x := by simp [Delta24, hw3, hw4, hw5]
  refine ⟨hw3, hw4, hw5, hd, ?_⟩
  simp [CbarIn, hw3, hw4, hw5, hd]

/-- Deformed facet witness `S0xFac` on `fibre236 x t` for any `t ≠ 0`. -/
noncomputable def fibre236Fac {m : ℕ} {S : Fin m → Finset (Fin 7)} (F : S0xFac m S x)
    (hdet : det24 x ≠ 0) {t : ℝ} (ht : t ≠ 0) : S0xFac m S (fibre236 x t) where
  f i y := F.f i (stretch236 x t⁻¹ y)
  N i := stretch236 x t⁻¹ (F.N i)
  hN i y z := by
    rw [F.hN i (stretch236 x t⁻¹ y) (stretch236 x t⁻¹ z), stretch236_sub]
    simp only [stretch236, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (F.N i) (u236 x), real_inner_comm (y - z) (u236 x)]
    ring
  zero i v hv := by
    rw [fibre236, stretch236_comp hdet, inv_mul_cancel₀ ht]
    have hid : stretch236 x 1 (x v) = x v := by simp [stretch236]
    rw [hid]
    exact F.zero i v hv
  neg i v hv := by
    rw [fibre236, stretch236_comp hdet, inv_mul_cancel₀ ht]
    have hid : stretch236 x 1 (x v) = x v := by simp [stretch236]
    rw [hid]
    exact F.neg i v hv

/-! ## HD2: Corollaries on the `236` arc and `OB1` admissible `s`-interval -/

theorem fibre236_arc236_const (T : Type24 x) (t : ℝ) (i j : Fin 7) (l : ℝ) :
    let v := (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)
    stretch236 x t v = v ∧ ⟪fibre236 x t i - fibre236 x t j, v⟫ = ⟪x i - x j, v⟫ := by
  intro v
  have heta : eta236 x v = 0 := eta236_arc236 T l
  have huv : ⟪u236 x, v⟫ = 0 := by rw [u236_inner T.det_ne v, heta, mul_zero]
  have hfix : stretch236 x t v = v := by
    change v + (t - 1) • (⟪u236 x, v⟫ • u236 x) = v
    rw [huv]; simp
  refine ⟨hfix, ?_⟩
  have h1 := fibre236_depth T t i j v
  rw [hfix, heta, mul_zero, add_zero] at h1
  exact h1

theorem fibre236_OB1_affine (T : Type24 x) (t : ℝ) :
    ⟪fibre236 x t 0 - fibre236 x t 1, fibre236 x t 2 - fibre236 x t 1⟫ =
      ⟪x 0 - x 1, x 2 - x 1⟫ - sOfT x t * omega3 x ∧
    ⟪fibre236 x t 0 - fibre236 x t 1, fibre236 x t 6 - fibre236 x t 1⟫ =
      ⟪x 0 - x 1, x 6 - x 1⟫ - sOfT x t * omega3 x ∧
    ⟪fibre236 x t 2 - fibre236 x t 1, fibre236 x t 6 - fibre236 x t 1⟫ =
      ⟪x 2 - x 1, x 6 - x 1⟫ + sOfT x t := by
  have hb := eta236_basis T.det_ne
  refine ⟨?_, ?_, ?_⟩
  · simp only [fibre236, stretch236_sub, stretch236_inner T.det_ne, hb.1, hb.2.1]; ring
  · simp only [fibre236, stretch236_sub, stretch236_inner T.det_ne, hb.1, hb.2.2]; ring
  · simp only [fibre236, stretch236_sub, stretch236_inner T.det_ne, hb.2.1, hb.2.2]; ring

theorem fibre236_OB1_iff_s (T : Type24 x) (hw3 : 0 < omega3 x)
    {s : ℝ} (hs : -1 / ‖eta236Vec x‖ ^ 2 < s) :
    H24K.SAT.OB1 (fibre236 x (tOfS x s)) ↔
      ⟪x 0 - x 1, x 2 - x 1⟫ / omega3 x ≤ s ∧
      ⟪x 0 - x 1, x 6 - x 1⟫ / omega3 x ≤ s ∧
      s ≤ -⟪x 2 - x 1, x 6 - x 1⟫ := by
  have hst := (sOfT_tOfS T.det_ne hs).1
  have haff := fibre236_OB1_affine T (tOfS x s)
  rw [hst] at haff
  simp only [H24K.SAT.OB1, haff.1, haff.2.1, haff.2.2]
  constructor
  · rintro ⟨h02, h06, h26⟩
    refine ⟨?_, ?_, by linarith⟩
    · exact (div_le_iff₀ hw3).mpr (by linarith)
    · exact (div_le_iff₀ hw3).mpr (by linarith)
  · rintro ⟨h02, h06, h26⟩
    refine ⟨?_, ?_, by linarith⟩
    · have := (div_le_iff₀ hw3).mp h02; linarith
    · have := (div_le_iff₀ hw3).mp h06; linarith

/-! ## Rational example -/

private noncomputable def ex236_x : Fin 7 → ℝ³ := ![
  !₂[1, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 1, 0],
  !₂[1, 9/20, 9/10],
  !₂[1, -2/5, 1],
  !₂[1, 19/20, 1/10],
  !₂[0, -1/2, 1]
]

private noncomputable def ex236_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, -1/2],
  !₂[1, 1, -19/2],
  !₂[1, 0, 0],
  !₂[1, -10, -4],
  !₂[-1, 0, 0],
  !₂[-1/80, 1, 5/8],
  !₂[-4/5, 1, 3/2],
  !₂[-1/80, 1/8, 17/16]
]

private noncomputable def ex236_F : S0xFac 9 s0x_S24 ex236_x where
  f t p := ⟪ex236_N t, p⟫ + (![0, 0, -1, -1, -1, 0, -1, -1, -1] : Fin 9 → ℝ) t
  N := ex236_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex236_N, ex236_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex236_N, ex236_x, PiLp.inner_apply, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2]; try norm_num)

/-- Rational witness on the `236` fibre: `CbarIn x`, `OB1 x`, `S0xFac 9 s0x_S24 x`,
and deformed `fibre236 x (6/5)` preserving `CbarIn`, `OB1`, `S0xFac`, `h236`, and `236`-arc vanishing. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧
      CbarIn (fibre236 x (6/5)) ∧ H24K.SAT.OB1 (fibre236 x (6/5)) ∧
      Nonempty (S0xFac 9 s0x_S24 (fibre236 x (6/5))) ∧
      h236 x 2 = 0 ∧ h236 x 3 = 0 ∧ h236 x 6 = 0 ∧ h236 x 1 = 1 ∧
      eta236 x (x 3 - x 2) = 0 ∧ eta236 x (x 3 - x 6) = 0 := by
  have T : Type24 ex236_x := type24OfFac ex236_F
  have hdet : det24 ex236_x = 1 := by
    simp [det24, vol3, det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha3 : oblX0 ex236_x 3 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb3 : oblX2 ex236_x 3 = 9/10 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc3 : oblX6 ex236_x 3 = 9/10 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha4 : oblX0 ex236_x 4 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb4 : oblX2 ex236_x 4 = 1/10 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc4 : oblX6 ex236_x 4 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha5 : oblX0 ex236_x 5 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb5 : oblX2 ex236_x 5 = 1 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc5 : oblX6 ex236_x 5 = 1/10 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hw3 : omega3 ex236_x = 4/5 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 ex236_x = 10 := by simp [omega4, ha4, hb4, hc4]; try norm_num
  have hw5 : omega5 ex236_x = 10 := by simp [omega5, ha5, hb5, hc5]; try norm_num
  have hC : CbarIn ex236_x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 ex236_x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [ex236_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hC' : CbarIn (fibre236 ex236_x (6/5)) :=
    (fibre236_omega_CbarIn T.det_ne (by norm_num)).2.2.2.2.mpr hC
  have hs0 : 0 ≤ sOfT ex236_x (6/5) := by
    apply div_nonneg (by norm_num) (sq_nonneg _)
  have hnorm1 : 1 ≤ ‖eta236Vec ex236_x‖ ^ 2 := by
    have h1 := (eta236_basis T.det_ne).2.1
    have hcs : |⟪eta236Vec ex236_x, ex236_x 2 - ex236_x 1⟫| ≤
        ‖eta236Vec ex236_x‖ * ‖ex236_x 2 - ex236_x 1‖ :=
      abs_real_inner_le_norm _ _
    have hx21 : ‖ex236_x 2 - ex236_x 1‖ = 1 := by
      have hsq : ‖ex236_x 2 - ex236_x 1‖ ^ 2 = 1 := by
        simp [ex236_x, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      nlinarith [norm_nonneg (ex236_x 2 - ex236_x 1)]
    change |eta236 ex236_x (ex236_x 2 - ex236_x 1)| ≤ _ at hcs
    rw [h1, abs_one, hx21, mul_one] at hcs
    nlinarith [norm_nonneg (eta236Vec ex236_x)]
  have hs_le : sOfT ex236_x (6/5) ≤ 11/25 := by
    simp only [sOfT]
    have : ((6/5 : ℝ) ^ 2 - 1) = 11/25 := by norm_num
    rw [this]
    exact div_le_self (by norm_num) hnorm1
  have hOB1' : H24K.SAT.OB1 (fibre236 ex236_x (6/5)) := by
    have haff := fibre236_OB1_affine T (6/5)
    refine ⟨?_, ?_, ?_⟩
    · rw [haff.1, hw3]; linarith [hOB1.1]
    · rw [haff.2.1, hw3]; linarith [hOB1.2.1]
    · rw [haff.2.2]
      have he26 : ⟪ex236_x 2 - ex236_x 1, ex236_x 6 - ex236_x 1⟫ = -1/2 := by
        simp [ex236_x, PiLp.inner_apply, Fin.sum_univ_three]
      linarith
  have hv := h236_vals T
  have he32 : eta236 ex236_x (ex236_x 3 - ex236_x 2) = 0 := by
    rw [eta236_diff T, hv.2.2.1, hv.2.2.2.2, sub_zero]
  have he36 : eta236 ex236_x (ex236_x 3 - ex236_x 6) = 0 := by
    rw [eta236_diff T, hv.2.2.2.1, hv.2.2.2.2, sub_zero]
  exact ⟨ex236_x, ex236_F, hC, hOB1, hC', hOB1', ⟨fibre236Fac ex236_F T.det_ne (by norm_num)⟩,
    hv.2.2.1, hv.2.2.2.2, hv.2.2.2.1, hv.1, he32, he36⟩

end Minimality.T24.Fibre236
