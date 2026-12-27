module

public import MathlibSubset
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.FamilyCube

/-!
# A passage from a first-order opening, with a bound

`eventually_isRupert_of_opening` says that small displacements which open a symmetric solid at first order give passages.
Here "small" is a number.  A solid `K` has a mirror `S`.  The solid `P = E + O` has the mirror image `Q = E - O`, where `E` is near `K`
and `O` is small.  With an angular velocity `W` and a velocity `T`, turn `P` by the Cayley rotation of `-W/4`, turn `Q` by that of
`W/4`, and move them apart by `T`.  Then the two solids are, up to a common factor `k`,

  `M - U/2` and `M + U/2`,  where `M` is near `K` and `U` is near the first-order velocity `V = T + W × K - 2 O`.

The terms of order `|W|²` that do not contain `O` are in `M`, so they cancel in the difference.  `isRupert_of_bounds` turns this into a test.

* `det3_planar`: `|det (u, v, w)| |w| ≤ |w × u| |w × v|`, so only the parts of `u`, `v` in the picture matter.
* `contact_pos`: a corner of the inner solid is inside a side of the outer solid.
* `stays_pos`: the other vertices do not cross the sides.
-/

@[expose] public section

namespace NearSept.Bound
open Minimality SymOpen SymReq Finset NearSept.Cube
open scoped RealInnerProductSpace

/-! ## Determinants -/

theorem cross_sub_right (w u v : ℝ³) : cross w (u - v) = cross w u - cross w v := by
  ext k; fin_cases k <;> simp [cross] <;> ring

theorem cross_add_right (w u v : ℝ³) : cross w (u + v) = cross w u + cross w v := by
  ext k; fin_cases k <;> simp [cross] <;> ring

theorem cross_smul_right (w u : ℝ³) (c : ℝ) : cross w (c • u) = c • cross w u := by
  ext k; fin_cases k <;> simp [cross] <;> ring

theorem cross_smul_left' (w u : ℝ³) (c : ℝ) : cross (c • w) u = c • cross w u := by
  ext k; fin_cases k <;> simp [cross] <;> ring

theorem norm_cross_le (u v : ℝ³) : ‖cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross]
  simp
  linarith only [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

theorem det3_eq_left (u v w : ℝ³) : det3 u v w = -⟪u, cross w v⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem det3_eq_right (u v w : ℝ³) : det3 u v w = ⟪cross w u, v⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem abs_det3_le (u v w : ℝ³) : |det3 u v w| ≤ ‖u‖ * ‖cross w v‖ := by
  rw [det3_eq_left, abs_neg]; exact abs_real_inner_le_norm _ _

theorem abs_det3_le' (u v w : ℝ³) : |det3 u v w| ≤ ‖cross w u‖ * ‖v‖ := by
  rw [det3_eq_right]; exact abs_real_inner_le_norm _ _

theorem cross_cross_cross (u v w : ℝ³) : cross (cross w u) (cross w v) = det3 u v w • w := by
  ext k; fin_cases k <;> simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem det3_planar (u v w : ℝ³) : |det3 u v w| * ‖w‖ ≤ ‖cross w u‖ * ‖cross w v‖ := by
  have h := norm_cross_le (cross w u) (cross w v)
  rwa [cross_cross_cross, norm_smul, Real.norm_eq_abs] at h

/-- If `|w × u| ≤ s |w|`, then `|det (u, v, w)| ≤ s |w × v|`. -/
theorem abs_det3_le_of {u v w : ℝ³} {s : ℝ} (hw : 0 < ‖w‖) (hu : ‖cross w u‖ ≤ s * ‖w‖) : |det3 u v w| ≤ s * ‖cross w v‖ := by
  refine le_of_mul_le_mul_right ((det3_planar u v w).trans ?_) hw
  calc _ ≤ s * ‖w‖ * ‖cross w v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = _ := by ring

/-! ## The two tests -/

/-- `c` stays left of the side from `a` to `b` if every point moves by at most `s` in the picture. -/
def Stays (K : Fin 7 → ℝ³) (w : ℝ³) (s : ℝ) (c a b : Fin 7) : Prop :=
  2 * s * (‖cross w (K b - K a)‖ + ‖cross w (K c - K a)‖) + (2 * s) ^ 2 * ‖w‖ < det3 (K b - K a) (K c - K a) w

/-- The first-order velocity `V` to the left of the side `f` is greater than the terms of higher order. -/
def Gain (w : ℝ³) (z s r : ℝ) (f V : ℝ³) : Prop :=
  z * r * (‖cross w f‖ + s * ‖w‖) + s * ‖cross w V‖ < det3 f V w

theorem stays_pos {K : Fin 7 → ℝ³} {w : ℝ³} {s : ℝ} {c a b : Fin 7} (hw : 0 < ‖w‖) (h : Stays K w s c a b) {x y v : ℝ³}
    (hx : ‖cross w (x - K a)‖ ≤ s * ‖w‖) (hy : ‖cross w (y - K b)‖ ≤ s * ‖w‖) (hv : ‖cross w (v - K c)‖ ≤ s * ‖w‖) :
    0 < det3 (y - x) (v - x) w := by
  have hp : ‖cross w ((y - K b) - (x - K a))‖ ≤ 2 * s * ‖w‖ := by
    rw [cross_sub_right]; exact (norm_sub_le _ _).trans (by linarith)
  have hq : ‖cross w ((v - K c) - (x - K a))‖ ≤ 2 * s * ‖w‖ := by
    rw [cross_sub_right]; exact (norm_sub_le _ _).trans (by linarith)
  set p := (y - K b) - (x - K a) with ep
  set q := (v - K c) - (x - K a) with eq
  have e1 : y - x = (K b - K a) + p := by rw [ep]; abel
  have e2 : v - x = (K c - K a) + q := by rw [eq]; abel
  have e : det3 (y - x) (v - x) w = det3 (K b - K a) (K c - K a) w - det3 q (K b - K a) w + det3 p (K c - K a) w +
      det3 p q w := by
    rw [e1, e2]; simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 := abs_det3_le_of (v := K b - K a) hw hq
  have h2 := abs_det3_le_of (v := K c - K a) hw hp
  have h3 := abs_det3_le_of (v := q) hw hp
  have hs : 0 ≤ 2 * s := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hp) hw
  have h4 := mul_le_mul_of_nonneg_left hq hs
  unfold Stays at h
  rw [e]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h3).1]

/-- `f` is a side at the corner, `m` the change of the side, `u` the relative velocity of the other end, `V + ρ` that of the corner. -/
theorem contact_pos {w f m u V ρ : ℝ³} {z s r : ℝ} (hw : 0 < ‖w‖) (h : Gain w z s r f V) (hm : ‖m‖ ≤ 2 * z)
    (hu : ‖cross w u‖ ≤ 2 * (s - 2 * z) * ‖w‖) (hρ : ‖ρ‖ ≤ z * r) :
    0 < det3 (f + m + (1 / 2 : ℝ) • u) (V + ρ) w := by
  have e : det3 (f + m + (1 / 2 : ℝ) • u) (V + ρ) w = det3 f V w + det3 f ρ w + det3 m (V + ρ) w + 1 / 2 * det3 u (V + ρ) w := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 := (abs_det3_le' f ρ w).trans (mul_le_mul_of_nonneg_left hρ (norm_nonneg _))
  have h2 := (abs_det3_le m (V + ρ) w).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have h3 := abs_det3_le_of (v := V + ρ) hw hu
  have h4 : ‖cross w (V + ρ)‖ ≤ ‖cross w V‖ + ‖w‖ * (z * r) := by
    rw [cross_add_right]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_cross_le _ _).trans
      (mul_le_mul_of_nonneg_left hρ (norm_nonneg _))))
  have hs : 0 ≤ s - 2 * z := by
    have := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hu) hw
    linarith
  have hs' : 0 ≤ s := by linarith [(norm_nonneg m).trans hm]
  have h5 := mul_le_mul_of_nonneg_left h4 hs'
  unfold Gain at h
  rw [e]
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]

/-! ## The half turns -/

/-- The square of the length. -/
def nq (x : ℝ³) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem nq_eq (x : ℝ³) : nq x = ‖x‖ ^ 2 := by simp [nq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The even part of the Cayley rotation of `x`, times `1 + |x|²`. -/
noncomputable def ev (x v : ℝ³) : ℝ³ := v - nq x • v + (2 * ⟪x, v⟫) • x

theorem norm_ev_sub (x v : ℝ³) : ‖ev x v - v‖ = ‖x‖ ^ 2 * ‖v‖ := by
  have h : ‖ev x v - v‖ ^ 2 = (‖x‖ ^ 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, ← nq_eq, ← nq_eq, ← nq_eq]
    simp [ev, nq, PiLp.inner_apply, Fin.sum_univ_three]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

theorem exists_half_turn (x : ℝ³) : ∃ R ∈ SO3, ∀ v, R.toEuclideanLin v = (1 + nq x)⁻¹ • (ev x v + (2 : ℝ) • cross x v) := by
  obtain ⟨R, hR, h⟩ := exists_turn_SO3 x 1
  refine ⟨R, hR, fun v => ?_⟩
  have hd : (1 : ℝ) + nq x ≠ 0 := by unfold nq; positivity
  rw [h]
  unfold nq at *
  ext k
  fin_cases k <;> simp [ev, nq, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem det3_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (u v w : ℝ³) :
    det3 (R.toEuclideanLin u) (R.toEuclideanLin v) (R.toEuclideanLin w) = det3 u v w := by
  have hd : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have : det3 (R.toEuclideanLin u) (R.toEuclideanLin v) (R.toEuclideanLin w) = R.det * det3 u v w := by
    rw [Matrix.det_fin_three]
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  rw [this, hd, one_mul]

/-- `Q` is a mirror image of `P`.  If a rotated copy of `Q` fits in a rotated copy of `P`, then `P` is Rupert. -/
theorem isRupert_of_turned {P Q : Fin 7 → ℝ³} {S R R' : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ SO3) (hR' : R' ∈ SO3) {σ : Fin 7 → Fin 7} (hQ : ∀ i, S.toEuclideanLin (P i) = Q (σ i)) {τ w : ℝ³} (hw : w ≠ 0)
    (h : ∀ c, ∃ a b d, InTri w (R.toEuclideanLin (P a) - τ) (R.toEuclideanLin (P b) - τ) (R.toEuclideanLin (P d) - τ)
      (R'.toEuclideanLin (Q c) + τ)) : IsRupert (univ.image P) := by
  have hRR : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have hRt : R.transpose ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; simpa using hRR
  have back : ∀ v, R.toEuclideanLin (R.transpose.toEuclideanLin v) = v := fun v => by
    rw [← MinimalityExtra.tel_mul, hRR]; simp
  refine isRupert_of_inTri (L := R.transpose * (R' * S)) P (mul_mem hRt (mul_mem hR'.1 hS)) (R.transpose.toEuclideanLin ((2 : ℝ) • τ))
    (w := R.transpose.toEuclideanLin w) (fun e => hw (by rw [← back w, e, map_zero])) fun i => ?_
  obtain ⟨a, b, d, h⟩ := h (σ i)
  refine ⟨a, b, d, ?_⟩
  have key : ∀ u v u' v' : ℝ³, R.toEuclideanLin u = u' → R.toEuclideanLin v = v' → 0 < det3 u' v' w →
      0 < det3 u v (R.transpose.toEuclideanLin w) := fun u v u' v' hu hv h => by
    rw [← det3_SO3 hR, back, hu, hv]; exact h
  have e : ∀ v, R.toEuclideanLin ((R.transpose * (R' * S)).toEuclideanLin (P i) + R.transpose.toEuclideanLin ((2 : ℝ) • τ) - v) =
      R'.toEuclideanLin (Q (σ i)) + τ - (R.toEuclideanLin v - τ) := fun v => by
    rw [map_sub, map_add, MinimalityExtra.tel_mul, back, back, MinimalityExtra.tel_mul, hQ, two_smul]; abel
  have e' : ∀ u v, R.toEuclideanLin (u - v) = (R.toEuclideanLin u - τ) - (R.toEuclideanLin v - τ) := fun u v => by
    rw [map_sub]; abel
  exact ⟨key _ _ _ _ (e' _ _) (e' _ _) h.1, key _ _ _ _ (e' _ _) (e _) h.2.1, key _ _ _ _ (e' _ _) (e _) h.2.2.1,
    key _ _ _ _ (e' _ _) (e _) h.2.2.2⟩

/-! ## The passage -/

theorem InTri.smul {w a b c q : ℝ³} {k : ℝ} (hk : 0 < k) (h : InTri w a b c q) : InTri w (k • a) (k • b) (k • c) (k • q) := by
  have e : ∀ x y u v : ℝ³, det3 (k • x - k • y) (k • u - k • v) w = k ^ 2 * det3 (x - y) (u - v) w := fun x y u v => by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hk' : 0 < k ^ 2 := by positivity
  unfold InTri at *
  simp only [e]
  exact ⟨mul_pos hk' h.1, mul_pos hk' h.2.1, mul_pos hk' h.2.2.1, mul_pos hk' h.2.2.2⟩

/-- The first-order velocity. -/
noncomputable def velo (K O : Fin 7 → ℝ³) (W T : ℝ³) (c : Fin 7) : ℝ³ := T + cross W (K c) - (2 : ℝ) • O c

/-- How the vertex `c` stays in its triangle. -/
def Holds (K : Fin 7 → ℝ³) (w : ℝ³) (s : ℝ) (c : Fin 7) : Hold → Prop
  | .inner a b d => Stays K w s d a b ∧ Stays K w s c a b ∧ Stays K w s c b d ∧ Stays K w s c d a
  | .corner a b => Stays K w s b c a

def Gains (K : Fin 7 → ℝ³) (w : ℝ³) (z s r : ℝ) (V : ℝ³) (c : Fin 7) : Hold → Prop
  | .inner _ _ _ => True
  | .corner a b => Gain w z s r (K a - K c) V ∧ Gain w z s r (K c - K b) V

/-- **The bound.** `K` is the solid at the start, `E` the even and `O` the odd part of the displaced solid. -/
theorem isRupert_of_bounds {K E O : Fin 7 → ℝ³} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {σ : Fin 7 → Fin 7} (hEO : ∀ i, S.toEuclideanLin (E i + O i) = E (σ i) - O (σ i)) {e z s : ℝ} (he : e ≤ 1000) (hz : z = e + 3)
    (hK : ∀ c, ‖K c‖ ≤ 140000000) (hE : ∀ c, ‖E c - K c‖ ≤ e) (hO : ∀ c, ‖O c‖ ≤ e) {w W T : ℝ³} (hw : 0 < ‖w‖)
    (hW : ‖W‖ ≤ 1 / 2048) (hV : ∀ c, ‖cross w (velo K O W T c)‖ ≤ 2 * (s - 2 * z - 1) * ‖w‖) {C : Fin 7 → Hold}
    (hC : ∀ c, Holds K w s c (C c)) (hG : ∀ c, Gains K w z s ‖W‖ (velo K O W T c) c (C c)) :
    IsRupert (univ.image fun i => E i + O i) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (hO 0)
  set x : ℝ³ := (1 / 4 : ℝ) • W with hx
  have nx : ‖x‖ = ‖W‖ / 4 := by rw [hx, norm_smul]; norm_num; ring
  have nx1 : ‖x‖ ≤ 1 / 8192 := by rw [nx]; linarith
  have nx2 : ‖x‖ ^ 2 ≤ 1 / 67108864 := by
    have := pow_le_pow_left₀ (norm_nonneg x) nx1 2
    norm_num at this ⊢; exact this
  let M : Fin 7 → ℝ³ := fun c => ev x (E c) - (2 : ℝ) • cross x (O c)
  let U : Fin 7 → ℝ³ := fun c => T + cross W (E c) - (2 : ℝ) • ev x (O c)
  have hM : ∀ c, ‖M c - K c‖ ≤ z := fun c => by
    have e1 : M c - K c = (E c - K c) + (ev x (E c) - E c) - (2 : ℝ) • cross x (O c) := by simp only [M]; abel
    have h1 : ‖E c‖ ≤ 140001000 := by
      have := norm_add_le (E c - K c) (K c)
      rw [sub_add_cancel] at this
      linarith only [he, this, hE c, hK c]
    have h2 : ‖ev x (E c) - E c‖ ≤ 1 / 67108864 * 140001000 := by
      rw [norm_ev_sub]; exact mul_le_mul nx2 h1 (norm_nonneg _) (by norm_num)
    have h3 : ‖(2 : ℝ) • cross x (O c)‖ ≤ 2 * (1 / 8192 * 1000) := by
      rw [norm_smul, Real.norm_eq_abs, abs_two]
      refine mul_le_mul_of_nonneg_left ((norm_cross_le _ _).trans ?_) (by norm_num)
      exact mul_le_mul nx1 ((hO c).trans he) (norm_nonneg _) (by norm_num)
    rw [e1, hz]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans ?_)
    norm_num at h2 ⊢
    linarith only [h2, hE c]
  have hρ : ∀ c, ‖U c - velo K O W T c‖ ≤ z * ‖W‖ := fun c => by
    have e1 : U c - velo K O W T c = cross W (E c - K c) - (2 : ℝ) • (ev x (O c) - O c) := by
      simp only [U, velo, cross_sub_right, smul_sub]; abel
    have h1 : ‖cross W (E c - K c)‖ ≤ ‖W‖ * e :=
      (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_left (hE c) (norm_nonneg _))
    have h2 : ‖(2 : ℝ) • (ev x (O c) - O c)‖ ≤ ‖W‖ * 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_two, norm_ev_sub, nx]
      have h3 : ‖W‖ * ‖O c‖ ≤ 1 / 2048 * 1000 := mul_le_mul hW ((hO c).trans he) (norm_nonneg _) (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg W)
      have h5 : 2 * ((‖W‖ / 4) ^ 2 * ‖O c‖) = ‖W‖ * (‖W‖ * ‖O c‖) / 8 := by ring
      rw [h5]
      linarith only [h4, norm_nonneg W]
    rw [e1, hz]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by linarith [norm_nonneg W]))
  have hU : ∀ c, ‖cross w (U c)‖ ≤ 2 * (s - 2 * z) * ‖w‖ := fun c => by
    have e1 : U c = velo K O W T c + (U c - velo K O W T c) := by abel
    rw [e1, cross_add_right]
    have h1 : z * ‖W‖ ≤ 1 := by
      have := mul_le_mul (show z ≤ 1003 by linarith only [he, hz]) hW (norm_nonneg _) (by norm_num)
      linarith
    have h2 := (norm_cross_le w (U c - velo K O W T c)).trans (mul_le_mul_of_nonneg_left ((hρ c).trans h1) hw.le)
    refine (norm_add_le _ _).trans ((add_le_add (hV c) h2).trans ?_)
    linarith
  have hz0 : 0 ≤ z := by linarith
  -- both solids stay near `K` in the picture
  have near : ∀ c, ∀ k : ℝ, |k| = 1 / 2 → ‖cross w (M c + k • U c - K c)‖ ≤ s * ‖w‖ := fun c k hk => by
    have e1 : M c + k • U c - K c = (M c - K c) + k • U c := by abel
    rw [e1, cross_add_right, cross_smul_right]
    have h1 := (norm_cross_le w (M c - K c)).trans (mul_le_mul_of_nonneg_left (hM c) hw.le)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hk]
    linarith only [h1, hU c, mul_nonneg hz0 hw.le]
  have nA := fun c => near c (-(1 / 2)) (by norm_num)
  have nB := fun c => near c (1 / 2) (by norm_num)
  have tri : ∀ c, ∃ a b d, InTri w (M a + (-(1 / 2) : ℝ) • U a) (M b + (-(1 / 2) : ℝ) • U b) (M d + (-(1 / 2) : ℝ) • U d)
      (M c + (1 / 2 : ℝ) • U c) := fun c => by
    have h1 := hC c
    have h2 := hG c
    cases hc : C c with
    | inner a b d =>
      rw [hc] at h1
      exact ⟨a, b, d, stays_pos hw h1.1 (nA _) (nA _) (nA _), stays_pos hw h1.2.1 (nA _) (nA _) (nB _),
        stays_pos hw h1.2.2.1 (nA _) (nA _) (nB _), stays_pos hw h1.2.2.2 (nA _) (nA _) (nB _)⟩
    | corner a b =>
      rw [hc] at h1 h2
      have eU : U c = velo K O W T c + (U c - velo K O W T c) := by abel
      have hm : ∀ i j, ‖(M i - K i) - (M j - K j)‖ ≤ 2 * z := fun i j =>
        (norm_sub_le _ _).trans (by linarith [hM i, hM j])
      refine ⟨c, a, b, stays_pos hw h1 (nA _) (nA _) (nA _), ?_, ?_, ?_⟩
      · have := contact_pos (u := -U a) hw h2.1 (hm a c) (by
          rw [← neg_one_smul ℝ (U a), cross_smul_right, norm_smul]; simpa using hU a) (hρ c)
        rw [← eU] at this
        refine this.trans_eq ?_
        simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      · have := stays_pos hw h1 (nB c) (nA a) (nA b)
        refine this.trans_eq ?_
        simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      · have := contact_pos (u := U b) hw h2.2 (hm c b) (hU b) (hρ c)
        rw [← eU] at this
        refine this.trans_eq ?_
        simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  obtain ⟨R, hR, hR1⟩ := exists_half_turn (-x)
  obtain ⟨R', hR', hR1'⟩ := exists_half_turn x
  have hk : 0 < (1 + nq x)⁻¹ := by unfold nq; positivity
  have eW : W = (4 : ℝ) • x := by rw [hx, smul_smul]; norm_num
  have ex : ∀ v, ev (-x) v = ev x v := fun v => by simp [ev, nq]
  have ec : ∀ v, cross (-x) v = -cross x v := fun v => by
    rw [← neg_one_smul ℝ x, cross_smul_left', neg_one_smul]
  have ea : ∀ u v, ev x (u + v) = ev x u + ev x v := fun u v => by
    simp only [ev, smul_add, inner_add_right, mul_add, add_smul]; abel
  have es : ∀ u v, ev x (u - v) = ev x u - ev x v := fun u v => by
    simp only [ev, smul_sub, inner_sub_right, mul_sub, sub_smul]; abel
  have eA : ∀ c, R.toEuclideanLin (E c + O c) - ((1 + nq x)⁻¹ * (1 / 2)) • T =
      (1 + nq x)⁻¹ • (M c + (-(1 / 2) : ℝ) • U c) := fun c => by
    rw [hR1, show nq (-x) = nq x by simp [nq], mul_smul, ← smul_sub, ex, ea, ec, cross_add_right]
    simp only [M, U, eW, cross_smul_left']
    congr 1
    module
  have eB : ∀ c, R'.toEuclideanLin (E c - O c) + ((1 + nq x)⁻¹ * (1 / 2)) • T =
      (1 + nq x)⁻¹ • (M c + (1 / 2 : ℝ) • U c) := fun c => by
    rw [hR1', mul_smul, ← smul_add, es, cross_sub_right]
    simp only [M, U, eW, cross_smul_left']
    congr 1
    module
  refine isRupert_of_turned (Q := fun i => E i - O i) (τ := ((1 + nq x)⁻¹ * (1 / 2)) • T) hS hR hR' hEO (norm_pos_iff.mp hw) fun c => ?_
  obtain ⟨a, b, d, h⟩ := tri c
  refine ⟨a, b, d, ?_⟩
  simp only [eA, eB]
  exact InTri.smul hk h

end NearSept.Bound
