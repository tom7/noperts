module

public import MinimalityExtra.ShearInThePentagon

/-!
# Three motions at the view along an edge

Seven points: the tip `x 6`, three points `x 0`, `x 1`, `x 2` and three points `x 3`, `x 4`, `x 5`. Nothing is assumed about the surface.
Let `P = x i - x 6`, `Q = x j - x 6`, `R = x k - x 6` for distinct `i`, `j`, `k`, and look along `u = Q - R`. Then `Q` and `R` are on one point of the screen,
and the shadow is a pentagon `x 6`, `R`/`Q`, `x (3 + i)`, `x (3 + k)`, `x i`. A small tilt of the view decides which of `x j`, `x k` is the corner.

- `rows`: the ten inequalities for a velocity that points into the pentagon at its five corners.
- `slideR`, `slideQ`, `slideZ`, `slideLevel`: solutions of the ten inequalities.
- `of_corners`: a motion, from the pentagon. `of_slide`: the view next to `u`.
- `case_A`, `case_B`, `case_C`, `case_B0`, `case_A0`, `case_cor`: the theorems.
- `exA_isLocallyRupert`, `exB_isLocallyRupert`, `exC_isLocallyRupert`: examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.ThreeSlides

open ShearInThePentagon (cr hasMotionForScreen det_screen_left affine_ne_near)

/-! ## Small facts -/

theorem pos_near {f : ℝ → ℝ} (c : ContinuousAt f 0) (h : 0 < f 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
  (c.eventually_const_lt h).filter_mono nhdsWithin_le_nhds

/-- Independent vectors. -/
theorem coeffs_zero {C P u : ℝ³} (hD : Minimality.det3 C P u ≠ 0) {a b c : ℝ} (h : a • C + b • P + c • u = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have z : ∀ w : ℝ³, Minimality.det3 0 w u = 0 := fun w => by
    simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  have rep : ∀ w : ℝ³, Minimality.det3 w w u = 0 := fun w => by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have flip : Minimality.det3 P C u = -Minimality.det3 C P u := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have h1 := det_screen_left C P u P a b c
  have h2 := det_screen_left C P u C a b c
  rw [h, z, rep, mul_zero, add_zero] at h1
  rw [h, z, rep, mul_zero, zero_add, flip] at h2
  have a0 : a = 0 := (mul_eq_zero.1 h1.symm).resolve_right hD
  have b0 : b = 0 := (mul_eq_zero.1 h2.symm).resolve_right (neg_ne_zero.2 hD)
  subst a0 b0
  rw [zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at h
  refine ⟨rfl, rfl, h.resolve_right fun k => hD ?_⟩
  simp [k, Minimality.det3]

/-- A vector is determined by its products with a basis. -/
theorem eq_zero_of_inner {C P u V : ℝ³} (hD : Minimality.det3 C P u ≠ 0) (h1 : ⟪C, V⟫ = 0) (h2 : ⟪P, V⟫ = 0) (h3 : ⟪u, V⟫ = 0) : V = 0 := by
  have e : Minimality.det3 C P u • V = ⟪C, V⟫ • Minimality.cross P u + ⟪P, V⟫ • Minimality.cross u C + ⟪u, V⟫ • Minimality.cross C P := by
    ext n
    fin_cases n <;>
    · simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
      ring
  rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hD

/-! ## The ten inequalities -/

/-- The first screen coordinate of the velocity of the point `B` at the view `W`. -/
noncomputable def v1 (W P : ℝ³) (e g s : ℝ) (B : ℝ³) : ℝ := e + g * ⟪W, B⟫ + s * ⟪P, B⟫

/-- The second screen coordinate. -/
noncomputable def v2 (W C : ℝ³) (s f h : ℝ) (B : ℝ³) : ℝ := f + h * ⟪W, B⟫ - s * ⟪C, B⟫

/-- The ten products of the velocities with the inward normals, at the corners `0`, `C`, `X`, `Z`, `P`. -/
noncomputable def rows (A K m : ℝ) (W P C X Z : ℝ³) (e g s f h : ℝ) : Fin 10 → ℝ :=
  ![v1 W P e g s 0, v2 W C s f h 0, v2 W C s f h C, v2 W C s f h C - A * v1 W P e g s C, v2 W C s f h X - A * v1 W P e g s X,
    -K * v1 W P e g s X - v2 W C s f h X, -K * v1 W P e g s Z - v2 W C s f h Z, m * v1 W P e g s Z - v2 W C s f h Z,
    m * v1 W P e g s P - v2 W C s f h P, v1 W P e g s P]

/-- The ten inequalities have a solution. -/
def Solvable (A K m : ℝ) (W P C X Z : ℝ³) : Prop := ∃ e g s f h, ∀ n, 0 < rows A K m W P C X Z e g s f h n

/-- A start which satisfies the inequalities weakly, and a correction which is positive where the start is zero. -/
theorem of_correction {A K m : ℝ} {W P C X Z : ℝ³} (e g s f h e' g' s' f' h' : ℝ)
    (H : ∀ n, 0 < rows A K m W P C X Z e g s f h n ∨ rows A K m W P C X Z e g s f h n = 0 ∧ 0 < rows A K m W P C X Z e' g' s' f' h' n) :
    Solvable A K m W P C X Z := by
  have lin : ∀ t : ℝ, ∀ n, rows A K m W P C X Z (e + t * e') (g + t * g') (s + t * s') (f + t * f') (h + t * h') n =
      rows A K m W P C X Z e g s f h n + t * rows A K m W P C X Z e' g' s' f' h' n := fun t n => by
    fin_cases n <;> simp [rows, v1, v2] <;> ring
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, 0 < rows A K m W P C X Z e g s f h n + t * rows A K m W P C X Z e' g' s' f' h' n := by
    refine eventually_all.2 fun n => ?_
    rcases H n with k | ⟨k, k'⟩
    · exact pos_near (by fun_prop) (by simpa using k)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [k, zero_add]; exact mul_pos ht k'
  obtain ⟨t, ht⟩ := ev.exists
  exact ⟨_, _, _, _, _, fun n => (lin t n).symm ▸ ht n⟩

/-- **`x k` is the corner** (`C = R`). The determinant is `⟪W, V⟫` with a vector `V` which does not depend on the view. -/
theorem slideR {a bc K m γ : ℝ} {W P C X Z : ℝ³} (hX : X = a • P + bc • C + γ • W) (a0 : 0 < a) (bc1 : 1 < bc) (K0 : 0 < K) (mA : m < a / (bc - 1))
    (p0 : 0 < ⟪W, P⟫) (px : ⟪W, P⟫ < ⟪W, X⟫) (pz : ⟪W, P⟫ < ⟪W, Z⟫) (rp : ⟪W, C⟫ < ⟪W, P⟫)
    (det : ⟪W, ⟪X - C, C - P⟫ • (X - P) - ⟪X - C, X - P⟫ • (C - P)⟫ ≠ 0) : Solvable (a / (bc - 1)) K m W P C X Z := by
  obtain ⟨A, hA⟩ : ∃ A, A = a / (bc - 1) := ⟨_, rfl⟩
  rw [← hA] at mA ⊢
  have A0 : 0 < A := hA ▸ div_pos a0 (sub_pos.2 bc1)
  have hF : (bc - 1) • (C + A • P) = X - C - γ • W := by
    rw [smul_add, smul_smul, hA, mul_div_cancel₀ _ (sub_pos.2 bc1).ne', hX]; module
  obtain ⟨F, F_def⟩ : ∃ F, F = C + A • P := ⟨_, rfl⟩
  rw [← F_def] at hF
  have FB : ∀ B, ⟪F, B⟫ = ⟪C, B⟫ + A * ⟪P, B⟫ := fun B => by rw [F_def, inner_add_left, real_inner_smul_left]
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪W, P⟫ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪W, C⟫ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ⟪W, X⟫ := ⟨_, rfl⟩
  rw [← hp] at p0 px pz rp
  rw [← hx] at px
  rw [← hr] at rp
  have xr : 0 < x - r := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = (x - p) * (⟪F, C⟫ - ⟪F, P⟫) + (p - r) * (⟪F, X⟫ - ⟪F, P⟫) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := fun k => det (by
    have e : (bc - 1) * N = ⟪W, ⟪X - C, C - P⟫ • (X - P) - ⟪X - C, X - P⟫ • (C - P)⟫ := by
      have s : ∀ B, (bc - 1) * ⟪F, B⟫ = ⟪X - C, B⟫ - γ * ⟪W, B⟫ := fun B => by
        rw [← real_inner_smul_left, hF, inner_sub_left (X - C), real_inner_smul_left]
      have e1 : (bc - 1) * N = (x - p) * ((bc - 1) * ⟪F, C⟫ - (bc - 1) * ⟪F, P⟫) + (p - r) * ((bc - 1) * ⟪F, X⟫ - (bc - 1) * ⟪F, P⟫) := by
        rw [hN]; ring
      rw [e1, s, s, s]
      simp only [inner_sub_right, real_inner_smul_right, ← hp, ← hr, ← hx]
      ring
    rw [← e, k, mul_zero])
  obtain ⟨s, hs⟩ : ∃ s, s = -N := ⟨_, rfl⟩
  have sN : s * N < 0 := by rw [hs, neg_mul, neg_lt_zero]; exact mul_self_pos.2 N0
  obtain ⟨UP, hUP⟩ : ∃ UP, UP = s * N / (x - r) / 2 := ⟨_, rfl⟩
  have UP0 : UP < 0 := hUP ▸ div_neg_of_neg_of_pos (div_neg_of_neg_of_pos sN xr) two_pos
  obtain ⟨d, hd⟩ : ∃ d, d = -(s * N / (x - r)) / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact div_pos (neg_pos.2 (div_neg_of_neg_of_pos sN xr)) two_pos
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = s * (⟪F, X⟫ - ⟪F, C⟫) / (x - r) := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = s * ⟪F, C⟫ - u1 * r + d := ⟨_, rfl⟩
  have UC : u0 + u1 * r - s * ⟪F, C⟫ = d := by rw [hu0]; ring
  have UX : u0 + u1 * x - s * ⟪F, X⟫ = d := by
    rw [hu0, hu1]; field_simp; ring
  have UPe : u0 + u1 * p - s * ⟪F, P⟫ = UP := by
    rw [hUP, hu0, hd, hu1, hN]; field_simp; ring
  obtain ⟨t, ht⟩ : ∃ t, t = -UP / (2 * (A - m)) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos (neg_pos.2 UP0) (mul_pos two_pos (sub_pos.2 mA))
  have tm : (A - m) * t = -UP / 2 := by
    have : A - m ≠ 0 := (sub_pos.2 mA).ne'
    rw [ht]; field_simp
  obtain ⟨e', he'⟩ : ∃ e', e' = t - s * ⟪P, P⟫ := ⟨_, rfl⟩
  -- the start is `(p - height) (1, A)`
  have a1 : ∀ B, v1 W P p (-1) 0 B = p - ⟪W, B⟫ := fun B => by unfold v1; ring
  have a2 : ∀ B, v2 W C 0 (p * A) (-A) B = A * (p - ⟪W, B⟫) := fun B => by unfold v2; ring
  -- the correction
  have b1 : v1 W P e' 0 s P = t := by unfold v1; rw [he']; ring
  have b2 : ∀ B, v2 W C s (u0 + A * e') u1 B - A * v1 W P e' 0 s B = u0 + u1 * ⟪W, B⟫ - s * ⟪F, B⟫ := fun B => by
    unfold v1 v2; rw [FB]; ring
  refine of_correction p (-1) 0 (p * A) (-A) e' 0 s (u0 + A * e') u1 fun n => ?_
  have xp : 0 < x - p := sub_pos.2 px
  have zp : 0 < ⟪W, Z⟫ - p := sub_pos.2 pz
  have rp' : 0 < p - r := sub_pos.2 rp
  fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val, a1, a2, inner_zero_right, ← hp, ← hr, ← hx, sub_zero]
  · exact .inl p0
  · exact .inl (mul_pos A0 p0)
  · exact .inl (mul_pos A0 rp')
  · refine .inr ⟨by ring, ?_⟩
    rw [b2, ← hr, UC]; exact d0
  · refine .inr ⟨by ring, ?_⟩
    rw [b2, ← hx, UX]; exact d0
  · exact .inl (lt_of_lt_of_eq (mul_pos (add_pos K0 A0) xp) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos (add_pos K0 A0) zp) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos (sub_pos.2 mA) zp) (by ring))
  · refine .inr ⟨by ring, ?_⟩
    have k := b2 P
    rw [← hp, UPe, b1] at k
    have e : m * v1 W P e' 0 s P - v2 W C s (u0 + A * e') u1 P = -UP / 2 := by
      rw [b1]; linear_combination -k - tm
    rw [e]; exact div_pos (neg_pos.2 UP0) two_pos
  · exact .inr ⟨by ring, by rw [b1]; exact t0⟩

/-- **`x j` is the corner** (`C = Q`), and `x i` is below the tip. -/
theorem slideQ {l st A K m γ : ℝ} {W P C X Z : ℝ³} (hZ : Z = l • P + st • C + γ • W) (st0 : 0 < st) (hm : m = (l - 1) / st) (A0 : 0 < A) (Km : 0 < K + m)
    (m0 : m < 0) (p0 : ⟪W, P⟫ < 0) (x0 : 0 < ⟪W, X⟫) (z0 : 0 < ⟪W, Z⟫) (q0 : 0 < ⟪W, C⟫)
    (det : ⟪W, ⟪Z - P, P⟫ • Z - ⟪Z - P, Z⟫ • P⟫ ≠ 0) : Solvable A K m W P C X Z := by
  have hF : st • (C + m • P) = Z - P - γ • W := by
    rw [smul_add, smul_smul, hm, mul_div_cancel₀ _ st0.ne', hZ]; module
  obtain ⟨F, F_def⟩ : ∃ F, F = C + m • P := ⟨_, rfl⟩
  rw [← F_def] at hF
  have FB : ∀ B, ⟪F, B⟫ = ⟪C, B⟫ + m * ⟪P, B⟫ := fun B => by rw [F_def, inner_add_left, real_inner_smul_left]
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪W, P⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪W, Z⟫ := ⟨_, rfl⟩
  rw [← hp] at p0
  rw [← hz] at z0
  have zp : 0 < z - p := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ⟪F, P⟫ * z - ⟪F, Z⟫ * p := ⟨_, rfl⟩
  have M0 : M ≠ 0 := fun k => det (by
    have e : st * M = ⟪W, ⟪Z - P, P⟫ • Z - ⟪Z - P, Z⟫ • P⟫ := by
      have s : ∀ B, st * ⟪F, B⟫ = ⟪Z - P, B⟫ - γ * ⟪W, B⟫ := fun B => by
        rw [← real_inner_smul_left, hF, inner_sub_left (Z - P), real_inner_smul_left]
      have e1 : st * M = (st * ⟪F, P⟫) * z - (st * ⟪F, Z⟫) * p := by rw [hM]; ring
      rw [e1, s, s]
      simp only [inner_sub_right, real_inner_smul_right, ← hp, ← hz]
      ring
    rw [← e, k, mul_zero])
  obtain ⟨d, hd⟩ : ∃ d, d = M * M / (z - p) / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ div_pos (div_pos (mul_self_pos.2 M0) zp) two_pos
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = M * (⟪F, Z⟫ - ⟪F, P⟫) / (z - p) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = M * ⟪F, P⟫ - c1 * p - d := ⟨_, rfl⟩
  have VP : c0 + c1 * p - M * ⟪F, P⟫ = -d := by rw [hc0]; ring
  have VZ : c0 + c1 * z - M * ⟪F, Z⟫ = -d := by rw [hc0, hc1]; field_simp; ring
  have VT : c0 = d := by
    rw [hc0, hc1, hd, hM]; field_simp; ring
  obtain ⟨t, ht⟩ : ∃ t, t = d / (-m) / 2 := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos (div_pos d0 (neg_pos.2 m0)) two_pos
  have mt : m * t = -d / 2 := by
    have := m0.ne
    rw [ht]; field_simp
  -- the start is `-height (1, m)`
  have a1 : ∀ B, v1 W P 0 (-1) 0 B = -⟪W, B⟫ := fun B => by unfold v1; ring
  have a2 : ∀ B, v2 W C 0 0 (-m) B = -(m * ⟪W, B⟫) := fun B => by unfold v2; ring
  -- the correction
  have b1 : v1 W P t 0 M 0 = t := by unfold v1; simp
  have b2 : ∀ B, v2 W C M (c0 + m * t) c1 B - m * v1 W P t 0 M B = c0 + c1 * ⟪W, B⟫ - M * ⟪F, B⟫ := fun B => by
    unfold v1 v2; rw [FB]; ring
  have b3 : v2 W C M (c0 + m * t) c1 0 = d / 2 := by
    unfold v2; rw [inner_zero_right, inner_zero_right]; linear_combination VT + mt
  refine of_correction 0 (-1) 0 0 (-m) t 0 M (c0 + m * t) c1 fun n => ?_
  have q' := mul_pos q0 (neg_pos.2 m0)
  fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val, a1, a2, inner_zero_right, ← hp, ← hz]
  · exact .inr ⟨by ring, by rw [b1]; exact t0⟩
  · exact .inr ⟨by ring, by rw [b3]; exact half_pos d0⟩
  · exact .inl (lt_of_lt_of_eq q' (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos q0 (sub_pos.2 (m0.trans A0))) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos x0 (sub_pos.2 (m0.trans A0))) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos Km x0) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos Km z0) (by ring))
  · refine .inr ⟨by ring, ?_⟩
    have k := b2 Z
    rw [← hz, VZ] at k
    linarith
  · refine .inr ⟨by ring, ?_⟩
    have k := b2 P
    rw [← hp, VP] at k
    linarith
  · exact .inl (neg_pos.2 p0)

/-- As `slideQ`, for `x i` at the height of the tip. No determinant. -/
theorem slideLevel {A K m : ℝ} {W P C X Z : ℝ³} (A0 : 0 < A) (Km : 0 < K + m) (m0 : m < 0) (p0 : ⟪W, P⟫ = 0) (PC : ⟪P, C⟫ < 0) 
    (x0 : 0 < ⟪W, X⟫) (z0 : 0 < ⟪W, Z⟫) (q0 : 0 < ⟪W, C⟫) : Solvable A K m W P C X Z := by
  have PP : 0 ≤ ⟪P, P⟫ := real_inner_self_nonneg
  obtain ⟨F, F_def⟩ : ∃ F, F = C + m • P := ⟨_, rfl⟩
  have FB : ∀ B, ⟪F, B⟫ = ⟪C, B⟫ + m * ⟪P, B⟫ := fun B => by rw [F_def, inner_add_left, real_inner_smul_left]
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪W, Z⟫ := ⟨_, rfl⟩
  rw [← hz] at z0
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪F, P⟫ := ⟨_, rfl⟩
  have sC : s = ⟪P, C⟫ + m * ⟪P, P⟫ := by rw [hs, FB, real_inner_comm]
  have s0 : s < 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg m0.le PP
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = s * ⟪P, C⟫ / (-m) := ⟨_, rfl⟩
  have c_pos : 0 < c := hc ▸ div_pos (mul_pos_of_neg_of_neg s0 PC) (neg_pos.2 m0)
  have mc : (-m) * c = s * ⟪P, C⟫ := by
    have := m0.ne
    rw [hc]; field_simp
  obtain ⟨d, hd⟩ : ∃ d, d = (-m) * c / 4 := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ div_pos (mul_pos (neg_pos.2 m0) c_pos) (by norm_num)
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = s * (⟪F, Z⟫ - s) / z := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = s * s - d := ⟨_, rfl⟩
  have VP : c0 - s * ⟪F, P⟫ = -d := by rw [hc0, ← hs]; ring
  have VZ : c0 + c1 * z - s * ⟪F, Z⟫ = -d := by rw [hc0, hc1]; field_simp; ring
  obtain ⟨t, ht⟩ : ∃ t, t = c0 / (-m) - c / 4 := ⟨_, rfl⟩
  have mt : (-m) * t = c0 - d := by
    have := m0.ne
    rw [ht, hd]; field_simp; ring
  have c0d : 0 < c0 - d := by
    have k : (-m) * c ≤ s * s := by
      rw [mc]
      exact mul_le_mul_of_nonpos_left (by have := mul_nonpos_of_nonpos_of_nonneg m0.le PP; linarith) s0.le
    have := mul_pos (neg_pos.2 m0) c_pos
    rw [hc0, hd]; linarith
  have t0 : 0 < t := pos_of_mul_pos_right (mt ▸ c0d) (neg_pos.2 m0).le
  have v1P : 0 < t + s * ⟪P, P⟫ := by
    refine pos_of_mul_pos_right (a := -m) (lt_of_lt_of_eq (show 0 < (-m) * c / 2 from half_pos (mul_pos (neg_pos.2 m0) c_pos)) ?_) (neg_pos.2 m0).le
    rw [mul_add, mt, hc0, hd]
    linear_combination mc - s * sC
  have a1 : ∀ B, v1 W P 0 (-1) 0 B = -⟪W, B⟫ := fun B => by unfold v1; ring
  have a2 : ∀ B, v2 W C 0 0 (-m) B = -(m * ⟪W, B⟫) := fun B => by unfold v2; ring
  have b1 : v1 W P t 0 s 0 = t := by unfold v1; simp
  have b1P : v1 W P t 0 s P = t + s * ⟪P, P⟫ := by unfold v1; ring
  have b2 : ∀ B, v2 W C s (c0 + m * t) c1 B - m * v1 W P t 0 s B = c0 + c1 * ⟪W, B⟫ - s * ⟪F, B⟫ := fun B => by
    unfold v1 v2; rw [FB]; ring
  have b3 : v2 W C s (c0 + m * t) c1 0 = d := by
    unfold v2; rw [inner_zero_right, inner_zero_right]; linear_combination -mt
  refine of_correction 0 (-1) 0 0 (-m) t 0 s (c0 + m * t) c1 fun n => ?_
  have q' := mul_pos q0 (neg_pos.2 m0)
  fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val, a1, a2, inner_zero_right, ← hz, p0]
  · exact .inr ⟨by ring, by rw [b1]; exact t0⟩
  · exact .inr ⟨by ring, by rw [b3]; exact d0⟩
  · exact .inl (lt_of_lt_of_eq q' (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos q0 (sub_pos.2 (m0.trans A0))) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos x0 (sub_pos.2 (m0.trans A0))) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos Km x0) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos Km z0) (by ring))
  · refine .inr ⟨by ring, ?_⟩
    have k := b2 Z
    rw [← hz, VZ] at k
    linarith
  · refine .inr ⟨by ring, ?_⟩
    have k := b2 P
    rw [p0, mul_zero, add_zero, VP] at k
    linarith
  · exact .inr ⟨by ring, by rw [b1P]; exact v1P⟩

/-- **`x j` is the corner** (`C = Q`), and the motion stops `x (3 + k)`. -/
theorem slideZ {A K m : ℝ} {W P C X Z : ℝ³} (A0 : 0 < A) (K0 : 0 < K) (m0 : 0 < m) (z0 : 0 < ⟪W, Z⟫) (pz : ⟪W, P⟫ < ⟪W, Z⟫) (zx : ⟪W, Z⟫ < ⟪W, X⟫)
    (zq : ⟪W, Z⟫ < ⟪W, C⟫) (det : ⟪W, ⟪C, Z⟫ • C - ⟪C, C⟫ • Z⟫ ≠ 0) : Solvable A K m W P C X Z := by
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪W, Z⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪W, C⟫ := ⟨_, rfl⟩
  rw [← hz] at z0 pz zx zq
  rw [← hq] at zq
  have q0 : 0 < q := z0.trans zq
  obtain ⟨H, hH⟩ : ∃ H : ℝ³ → ℝ, H = fun B => ⟪C, B⟫ - ⟪C, C⟫ * ⟪W, B⟫ / q := ⟨_, rfl⟩
  have HC : H C = 0 := by rw [hH]; dsimp only; rw [← hq]; field_simp; ring
  have H0 : H 0 = 0 := by rw [hH]; simp
  have HZ : H Z ≠ 0 := fun k => det (by
    have e : q * H Z = ⟪W, ⟪C, Z⟫ • C - ⟪C, C⟫ • Z⟫ := by
      rw [hH]; dsimp only
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hz, ← hq]
      field_simp
    rw [← e, k, mul_zero])
  obtain ⟨s, hs⟩ : ∃ s, s = H Z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s * H Z / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd, hs]; exact div_pos (mul_self_pos.2 HZ) two_pos
  have a1 : ∀ B, v1 W P z (-1) 0 B = z - ⟪W, B⟫ := fun B => by unfold v1; ring
  have a2 : ∀ B, v2 W C 0 0 0 B = 0 := fun B => by unfold v2; ring
  obtain ⟨e', he'⟩ : ∃ e', e' = -(s * ⟪P, Z⟫) := ⟨_, rfl⟩
  have b1 : v1 W P e' 0 s Z = 0 := by unfold v1; rw [he']; ring
  have b2 : ∀ B, v2 W C s d (s * ⟪C, C⟫ / q) B = d - s * H B := fun B => by
    unfold v2; rw [hH]; ring
  refine of_correction z (-1) 0 0 0 e' 0 s d (s * ⟪C, C⟫ / q) fun n => ?_
  have dZ : d - s * H Z = -d := by rw [hd]; ring
  fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val, a1, a2, inner_zero_right, ← hz, ← hq, sub_zero, mul_zero, zero_sub, sub_self]
  · exact .inl z0
  · exact .inr ⟨by simp, by rw [b2, H0, mul_zero, sub_zero]; exact d0⟩
  · exact .inr ⟨by simp, by rw [b2, HC, mul_zero, sub_zero]; exact d0⟩
  · exact .inl (lt_of_lt_of_eq (mul_pos A0 (sub_pos.2 zq)) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos A0 (sub_pos.2 zx)) (by ring))
  · exact .inl (lt_of_lt_of_eq (mul_pos K0 (sub_pos.2 zx)) (by ring))
  · refine .inr ⟨by simp, ?_⟩
    rw [b1, b2, dZ]; linarith
  · refine .inr ⟨by simp, ?_⟩
    rw [b1, b2, dZ]; linarith
  · exact .inl (mul_pos m0 (sub_pos.2 pz))
  · exact .inl (sub_pos.2 pz)

/-! ## The pentagon -/

/-- A point strictly inside a strictly convex pentagon is strictly inside a triangle of corners. Why: two diagonals from a corner do not both pass through
the point, and some corner has no diagonal through the point. -/
theorem in_triangle (p : Fin 5 → ℝ × ℝ) (y : ℝ × ℝ) (side : ∀ i, 0 < cr (p (i + 1) - p i) (y - p i))
    (turn : ∀ i, 0 < cr (p (i + 2) - p i) (p (i + 3) - p i)) :
    ∃ a b c, 0 < cr (p b - p a) (y - p a) ∧ 0 < cr (p c - p b) (y - p b) ∧ 0 < cr (p a - p c) (y - p c) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 5 → ℝ, d = fun i => cr (p (i + 2) - p i) (y - p i) := ⟨_, rfl⟩
  have back : ∀ i, cr (p i - p (i + 3)) (y - p (i + 3)) = d (i + 3) := fun i => by
    have e : i + 3 + 2 = i := by rw [add_assoc]; exact add_eq_left.2 (by decide)
    rw [hd]; dsimp only
    rw [e]
  have not_both : ∀ i, ¬ (d i = 0 ∧ d (i + 3) = 0) := by
    rintro i ⟨h1, h2⟩
    have h3 : cr (p (i + 3) - p i) (y - p i) = 0 := by
      have := back i
      rw [h2] at this
      simp only [cr, Prod.fst_sub, Prod.snd_sub] at this ⊢
      linear_combination -this
    rw [hd] at h1; dsimp only at h1
    have t := (turn i).ne'
    simp only [cr, Prod.fst_sub, Prod.snd_sub] at h1 h3 t
    have z1 : y.1 - (p i).1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (y.1 - (p i).1) * _ = 0)).resolve_right t
      linear_combination ((p (i + 3)).1 - (p i).1) * h1 - ((p (i + 2)).1 - (p i).1) * h3
    have z2 : y.2 - (p i).2 = 0 := by
      refine (mul_eq_zero.1 (?_ : (y.2 - (p i).2) * _ = 0)).resolve_right t
      linear_combination ((p (i + 3)).2 - (p i).2) * h1 - ((p (i + 2)).2 - (p i).2) * h3
    have := side i
    simp only [cr, Prod.fst_sub, Prod.snd_sub, z1, z2] at this
    linarith
  have free : ∃ i, d i ≠ 0 ∧ d (i + 3) ≠ 0 := by
    have h0 : ¬ (d 0 = 0 ∧ d 3 = 0) := not_both 0
    have h1 : ¬ (d 1 = 0 ∧ d 4 = 0) := not_both 1
    have h2 : ¬ (d 2 = 0 ∧ d 0 = 0) := not_both 2
    have h3 : ¬ (d 3 = 0 ∧ d 1 = 0) := not_both 3
    have h4 : ¬ (d 4 = 0 ∧ d 2 = 0) := not_both 4
    by_contra! k
    have k0 : d 0 ≠ 0 → d 3 = 0 := k 0
    have k1 : d 1 ≠ 0 → d 4 = 0 := k 1
    have k2 : d 2 ≠ 0 → d 0 = 0 := k 2
    have k3 : d 3 ≠ 0 → d 1 = 0 := k 3
    have k4 : d 4 ≠ 0 → d 2 = 0 := k 4
    by_cases z0 : d 0 = 0
    · exact h2 ⟨k4 fun z4 => h1 ⟨k3 fun z3 => h0 ⟨z0, z3⟩, z4⟩, z0⟩
    · have z3 := k0 z0
      have z4 := k1 fun z => h3 ⟨z3, z⟩
      exact z0 (k2 fun z => h4 ⟨z4, z⟩)
  obtain ⟨i, n2, n3⟩ := free
  have s : ∀ j k : Fin 5, k = j + 1 → 0 < cr (p k - p j) (y - p j) := fun j k e => e ▸ side j
  have rev : ∀ j : Fin 5, cr (p j - p (j + 2)) (y - p (j + 2)) = -d j := fun j => by
    rw [hd]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have succ : ∀ j : Fin 5, j + 2 = j + 1 + 1 ∧ j + 3 = j + 2 + 1 ∧ j + 4 = j + 3 + 1 ∧ j = j + 4 + 1 := by decide
  obtain ⟨s2, s3, s4, s0⟩ := succ i
  have fwd : d i = cr (p (i + 2) - p i) (y - p i) := by rw [hd]
  rcases lt_or_gt_of_ne n2 with h2 | h2
  · exact ⟨i, i + 1, i + 2, s _ _ rfl, s _ _ s2, by rw [rev]; linarith⟩
  rcases lt_or_gt_of_ne n3 with h3 | h3
  · refine ⟨i, i + 3, i + 4, ?_, s _ _ s4, s _ _ s0⟩
    have e : i + 3 + 2 = i := by rw [add_assoc]; exact add_eq_left.2 (by decide)
    have k := rev (i + 3)
    rw [e] at k
    rw [k]; linarith
  · exact ⟨i, i + 2, i + 3, fwd ▸ h2, s _ _ s3, by rw [back]; exact h3⟩

/-- **A motion, from the pentagon.** The points `ι 0, …,
    ι 4` are the corners and `x 6` is the origin. The other points are strictly inside triangles of corners. -/
theorem of_corners (x : Fin 7 → ℝ³) (C P W : ℝ³) (hD : Minimality.det3 C P W ≠ 0) (p : Fin 5 → ℝ × ℝ) (ι : Fin 5 → Fin 7) (inj : Function.Injective ι)
    (chart : ∀ i, ∃ μ : ℝ, x (ι i) - x 6 = (p i).1 • C + (p i).2 • P + μ • W) (e g s f h : ℝ)
    (vel : ∀ i, 0 < cr (p (i + 1) - p i) (v1 W P e g s (x (ι i) - x 6), v2 W C s f h (x (ι i) - x 6)) ∧
      0 < cr (p i - p (i + 4)) (v1 W P e g s (x (ι i) - x 6), v2 W C s f h (x (ι i) - x 6)))
    (turn : ∀ i, 0 < cr (p (i + 1) - p i) (p (i + 4) - p i))
    (rest : ∀ m, (∃ i, m = ι i) ∨ ∃ y : ℝ × ℝ, (∃ μ : ℝ, x m - x 6 = y.1 • C + y.2 • P + μ • W) ∧
      ∃ a b c, 0 < cr (p b - p a) (y - p a) ∧ 0 < cr (p c - p b) (y - p b) ∧ 0 < cr (p a - p c) (y - p c)) :
    IsLocallyRupert (Finset.univ.image x) := by
  have data : ∀ m, ∃ y : ℝ × ℝ, (∃ μ : ℝ, x m - x 6 = y.1 • C + y.2 • P + μ • W) ∧ (∀ i, m = ι i → y = p i) ∧
      ((∃ i, m = ι i) ∨ ∃ a b c, 0 < cr (p b - p a) (y - p a) ∧ 0 < cr (p c - p b) (y - p b) ∧ 0 < cr (p a - p c) (y - p c)) := fun m => by
    by_cases k : ∃ i, m = ι i
    · obtain ⟨i, rfl⟩ := k
      exact ⟨p i, chart i, fun j e => by rw [inj e], .inl ⟨i, rfl⟩⟩
    · obtain ⟨y, c, t⟩ := (rest m).resolve_left k
      exact ⟨y, c, fun i e => absurd ⟨i, e⟩ k, .inr t⟩
  choose S c at_corner kind using data
  choose μ hμ using c
  have Sι : ∀ i, S (ι i) = p i := fun i => at_corner (ι i) i rfl
  refine hasMotionForScreen x 6 C P W hD S (fun m => (v1 W P e g s (x m - x 6), v2 W C s f h (x m - x 6))) μ hμ e h (-s) (-g) f
    (fun m => ?_) (fun m => ?_) fun m => ?_
  · simp only [v1, real_inner_comm W]; ring
  · simp only [v2, real_inner_comm W]; ring
  rcases kind m with ⟨i, rfl⟩ | ⟨a, b, d, t⟩
  · have n : i + 4 + 1 = i := by rw [add_assoc]; exact add_eq_left.2 (by decide)
    refine .inl ⟨ι (i + 4), ι (i + 1), ?_, ?_, ?_⟩
    · rw [Sι, Sι, Sι]; exact turn i
    · rw [Sι, Sι]; exact (vel i).1
    · rw [Sι, Sι]; exact (vel i).2
  · refine .inr ⟨ι a, ι b, ι d, ?_⟩
    rw [Sι, Sι, Sι]; exact t

/-- The numbers of a pentagon `(0,0)`, `(1,0)`, `(bc, a)`, `(st, l)`, `(0,1)` which is strictly convex. -/
structure Shape (a bc st l : ℝ) : Prop where
  a0 : 0 < a
  st0 : 0 < st
  bc1 : 1 < bc
  stbc : st < bc
  al : a < l
  turn : 0 < (bc - st) * (l - 1) + st * (l - a)

/-- The point `(y, z)` is strictly inside this pentagon. -/
structure Inside (a bc st l y z : ℝ) : Prop where
  s0 : 0 < z
  s1 : 0 < (bc - 1) * z - a * (y - 1)
  s2 : 0 < (st - bc) * (z - a) - (l - a) * (y - bc)
  s3 : 0 < -(st * (z - l)) - (1 - l) * (y - st)
  s4 : 0 < y

theorem Shape.stl {a bc st l : ℝ} (H : Shape a bc st l) : 1 < st + l := by
  obtain ⟨a0, st0, bc1, stbc, al, turn⟩ := H
  rcases le_or_gt 1 l with h | h
  · linarith
  rcases le_or_gt 1 st with h' | h'
  · linarith [a0.trans al]
  have h1 := mul_lt_mul_of_pos_right (show 1 - st < bc - st by linarith) (sub_pos.2 h)
  have h2 := mul_pos st0 a0
  linarith

theorem Shape.l0 {a bc st l : ℝ} (H : Shape a bc st l) : 0 < l := H.a0.trans H.al

theorem Shape.K0 {a bc st l : ℝ} (H : Shape a bc st l) : 0 < (l - a) / (bc - st) := div_pos (sub_pos.2 H.al) (sub_pos.2 H.stbc)

theorem Shape.Km {a bc st l : ℝ} (H : Shape a bc st l) : 0 < (l - a) / (bc - st) + (l - 1) / st := by
  have h1 := (sub_pos.2 H.stbc).ne'
  have h2 := H.st0.ne'
  have e : (l - a) / (bc - st) + (l - 1) / st = ((bc - st) * (l - 1) + st * (l - a)) / ((bc - st) * st) := by field_simp; ring
  rw [e]; exact div_pos H.turn (mul_pos (sub_pos.2 H.stbc) H.st0)

theorem Shape.A0 {a bc st l : ℝ} (H : Shape a bc st l) : 0 < a / (bc - 1) := div_pos H.a0 (sub_pos.2 H.bc1)

/-- **The view next to `u`.** `x ic - x 6 = C` and `x ih - x 6 = C + γh • u` are on one point of the screen. At the view `u - ε • w` the point `ic` is the
    corner of the
pentagon `x 6`, `ic`, `iX`, `iZ`, `iP`, and `ih` is inside. Here `w = γh • ((bc - 1 - k) • C + a • P)` with `0 < k`. -/
theorem of_slide (x : Fin 7 → ℝ³) (C P u : ℝ³) (hD : Minimality.det3 C P u ≠ 0) {a bc st l y z γX γZ γh γy k : ℝ} (H : Shape a bc st l)
    (In : Inside a bc st l y z) (k0 : 0 < k) (γ1 : γh * γh = 1) (ic iX iZ iP ih iy : Fin 7)
    (inj : Function.Injective ![6, ic, iX, iZ, iP]) (cover : ∀ m, m = 6 ∨ m = ic ∨ m = iX ∨ m = iZ ∨ m = iP ∨ m = ih ∨ m = iy)
    (hC : x ic - x 6 = C) (hP : x iP - x 6 = P) (hX : x iX - x 6 = a • P + bc • C + γX • u) (hZ : x iZ - x 6 = l • P + st • C + γZ • u)
    (hh : x ih - x 6 = C + γh • u) (hy : x iy - x 6 = z • P + y • C + γy • u)
    (solve : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ W : ℝ³, W = u - ε • (γh • ((bc - 1 - k) • C + a • P)) →
      ∀ a' bc' st' l' : ℝ, a' = a + ε * (γX * γh * a) → bc' = bc + ε * (γX * γh * (bc - 1 - k)) → st' = st + ε * (γZ * γh * (bc - 1 - k)) →
        l' = l + ε * (γZ * γh * a) → x iX - x 6 = a' • P + bc' • C + γX • W → x iZ - x 6 = l' • P + st' • C + γZ • W →
        Shape a' bc' st' l' → Solvable (a' / (bc' - 1)) ((l' - a') / (bc' - st')) ((l' - 1) / st') W P C (x iX - x 6) (x iZ - x 6)) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = bc - 1 - k := ⟨_, rfl⟩
  rw [← hμ] at solve
  obtain ⟨a', ha'⟩ : ∃ f : ℝ → ℝ, f = fun ε => a + ε * (γX * γh * a) := ⟨_, rfl⟩
  obtain ⟨bc', hbc'⟩ : ∃ f : ℝ → ℝ, f = fun ε => bc + ε * (γX * γh * μ) := ⟨_, rfl⟩
  obtain ⟨st', hst'⟩ : ∃ f : ℝ → ℝ, f = fun ε => st + ε * (γZ * γh * μ) := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ f : ℝ → ℝ, f = fun ε => l + ε * (γZ * γh * a) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ f : ℝ → ℝ, f = fun ε => y + ε * (γy * γh * μ) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ f : ℝ → ℝ, f = fun ε => z + ε * (γy * γh * a) := ⟨_, rfl⟩
  have ca : Continuous a' := by rw [ha']; fun_prop
  have cbc : Continuous bc' := by rw [hbc']; fun_prop
  have cst : Continuous st' := by rw [hst']; fun_prop
  have cl : Continuous l' := by rw [hl']; fun_prop
  have cy : Continuous y' := by rw [hy']; fun_prop
  have cz : Continuous z' := by rw [hz']; fun_prop
  have a0 : a' 0 = a := by rw [ha']; simp
  have bc0 : bc' 0 = bc := by rw [hbc']; simp
  have st0 : st' 0 = st := by rw [hst']; simp
  have l0 : l' 0 = l := by rw [hl']; simp
  have y0 : y' 0 = y := by rw [hy']; simp
  have z0 : z' 0 = z := by rw [hz']; simp
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Fin 5 → ℝ × ℝ, p = fun ε => ![(0, 0), (1, 0), (bc' ε, a' ε), (st' ε, l' ε), (0, 1)] := ⟨_, rfl⟩
  have cp : ∀ i, Continuous fun ε => p ε i := fun i => by
    rw [hp]; fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  have ccr : ∀ f g : ℝ → ℝ × ℝ, Continuous f → Continuous g → Continuous fun ε => cr (f ε) (g ε) := fun f g hf hg => by
    unfold cr; fun_prop
  -- the shape stays
  have eShape : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Shape (a' ε) (bc' ε) (st' ε) (l' ε) := by
    have h1 := pos_near (f := a') ca.continuousAt (a0 ▸ H.a0)
    have h2 := pos_near (f := st') cst.continuousAt (st0 ▸ H.st0)
    have h3 := pos_near (f := fun ε => bc' ε - 1) (by fun_prop) (by simpa only [bc0] using sub_pos.2 H.bc1)
    have h4 := pos_near (f := fun ε => bc' ε - st' ε) (by fun_prop) (by simpa only [bc0, st0] using sub_pos.2 H.stbc)
    have h5 := pos_near (f := fun ε => l' ε - a' ε) (by fun_prop) (by simpa only [l0, a0] using sub_pos.2 H.al)
    have h6 := pos_near (f := fun ε => (bc' ε - st' ε) * (l' ε - 1) + st' ε * (l' ε - a' ε)) (by fun_prop) (by simpa only [bc0, st0, l0, a0] using H.turn)
    filter_upwards [h1, h2, h3, h4, h5, h6] with ε h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, sub_pos.1 h3, sub_pos.1 h4, sub_pos.1 h5, h6⟩
  -- the point `iy` stays in its triangle
  have P0 : p 0 = ![(0, 0), (1, 0), (bc, a), (st, l), (0, 1)] := by rw [hp]; simp only [a0, bc0, st0, l0]
  have side : ∀ i, 0 < cr (p 0 (i + 1) - p 0 i) ((y, z) - p 0 i) := fun i => by
    rw [P0]
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val, cr, Prod.fst_sub, Prod.snd_sub]
    · linarith only [In.s0]
    · linarith only [In.s1]
    · linarith only [In.s2]
    · linarith only [In.s3]
    · linarith only [In.s4]
  have turns : ∀ i, 0 < cr (p 0 (i + 2) - p 0 i) (p 0 (i + 3) - p 0 i) := fun i => by
    rw [P0]
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val, cr, Prod.fst_sub, Prod.snd_sub]
    · have h1 := mul_lt_mul_of_pos_left H.al (zero_lt_one.trans H.bc1)
      have h2 := mul_lt_mul_of_pos_left H.stbc H.a0
      linarith only [h1, h2]
    · linarith only [H.stl]
    · linarith only [H.bc1]
    · linarith only [H.l0]
    · linarith only [H.a0, H.bc1]
  obtain ⟨ta, tb, tc, t1, t2, t3⟩ := in_triangle (p 0) (y, z) side turns
  have cq : Continuous fun ε => (y' ε, z' ε) := cy.prodMk cz
  have tri : ∀ a b : Fin 5, 0 < cr (p 0 b - p 0 a) ((y, z) - p 0 a) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < cr (p ε b - p ε a) ((y' ε, z' ε) - p ε a) :=
    fun a b h => pos_near (ccr _ _ ((cp b).sub (cp a)) (cq.sub (cp a))).continuousAt (by simpa only [y0, z0] using h)
  -- the point `ih` is inside the triangle at the corner `ic`
  have h1 := pos_near (f := fun ε => (bc' ε - 1) * a - a' ε * μ) (by fun_prop)
    (by simp only [a0, bc0]; exact lt_of_lt_of_eq (mul_pos H.a0 k0) (by rw [hμ]; ring))
  have h2 := pos_near (f := fun ε => a' ε + ε * (a' ε * μ - bc' ε * a)) (by fun_prop) (by simpa [a0] using H.a0)
  obtain ⟨ε, ε0, eS, t1', t2', t3', k1, k2, hs⟩ : ∃ ε : ℝ, 0 < ε ∧ Shape (a' ε) (bc' ε) (st' ε) (l' ε) ∧ 0 < cr (p ε tb - p ε ta) ((y' ε, z' ε) - p ε ta) ∧
      0 < cr (p ε tc - p ε tb) ((y' ε, z' ε) - p ε tb) ∧ 0 < cr (p ε ta - p ε tc) ((y' ε, z' ε) - p ε tc) ∧ 0 < (bc' ε - 1) * a - a' ε * μ ∧
      0 < a' ε + ε * (a' ε * μ - bc' ε * a) ∧ _ :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi 0)
        (eShape.and ((tri _ _ t1).and ((tri _ _ t2).and ((tri _ _ t3).and (h1.and (h2.and solve))))))).exists
  obtain ⟨W, hW⟩ : ∃ W, W = u - ε • (γh • (μ • C + a • P)) := ⟨_, rfl⟩
  have shift : ∀ α β γ : ℝ, α • P + β • C + γ • u = (α + ε * (γ * γh * a)) • P + (β + ε * (γ * γh * μ)) • C + γ • W := fun α β γ => by
    rw [hW]; module
  have eX : x iX - x 6 = a' ε • P + bc' ε • C + γX • W := by rw [hX, shift, ha', hbc']
  have eZ : x iZ - x 6 = l' ε • P + st' ε • C + γZ • W := by rw [hZ, shift, hl', hst']
  have eY : x iy - x 6 = z' ε • P + y' ε • C + γy • W := by rw [hy, shift, hz', hy']
  have eH : x ih - x 6 = (1 + ε * μ) • C + (ε * a) • P + γh • W := by
    have : x ih - x 6 = (0 : ℝ) • P + (1 : ℝ) • C + γh • u := by rw [hh]; module
    rw [this, shift, γ1, zero_add, one_mul, one_mul, add_comm ((ε * a) • P)]
  obtain ⟨e, g, s, f, h, R⟩ := hs W hW _ _ _ _ (by rw [ha']) (by rw [hbc']) (by rw [hst']) (by rw [hl']) eX eZ eS
  have hD' : Minimality.det3 C P W ≠ 0 := by
    have : Minimality.det3 C P W = Minimality.det3 C P u := by
      rw [hW]
      simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rwa [this]
  have e1 : (bc' ε - 1) ≠ 0 := (sub_pos.2 eS.bc1).ne'
  have e2 : (bc' ε - st' ε) ≠ 0 := (sub_pos.2 eS.stbc).ne'
  have e3 : st' ε ≠ 0 := eS.st0.ne'
  have pv : p ε = ![(0, 0), (1, 0), (bc' ε, a' ε), (st' ε, l' ε), (0, 1)] := by rw [hp]
  refine of_corners x C P W hD' (p ε) ![6, ic, iX, iZ, iP] inj (fun i => ?_) e g s f h (fun i => ?_) (fun i => ?_) fun m => ?_
  · rw [pv]
    fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val]
    · exact ⟨0, by simp⟩
    · exact ⟨0, by rw [hC]; module⟩
    · exact ⟨γX, by rw [eX]; module⟩
    · exact ⟨γZ, by rw [eZ]; module⟩
    · exact ⟨0, by rw [hP]; module⟩
  · rw [pv]
    have r0 : 0 < v1 W P e g s 0 := R 0
    have r1 : 0 < v2 W C s f h 0 := R 1
    have r2 : 0 < v2 W C s f h C := R 2
    have r3 := mul_pos (sub_pos.2 eS.bc1) (show 0 < v2 W C s f h C - a' ε / (bc' ε - 1) * v1 W P e g s C from R 3)
    have r4 := mul_pos (sub_pos.2 eS.bc1) (show 0 < v2 W C s f h (x iX - x 6) - a' ε / (bc' ε - 1) * v1 W P e g s (x iX - x 6) from R 4)
    have r5 := mul_pos (sub_pos.2 eS.stbc)
      (show 0 < -((l' ε - a' ε) / (bc' ε - st' ε)) * v1 W P e g s (x iX - x 6) - v2 W C s f h (x iX - x 6) from R 5)
    have r6 := mul_pos (sub_pos.2 eS.stbc)
      (show 0 < -((l' ε - a' ε) / (bc' ε - st' ε)) * v1 W P e g s (x iZ - x 6) - v2 W C s f h (x iZ - x 6) from R 6)
    have r7 := mul_pos eS.st0 (show 0 < (l' ε - 1) / st' ε * v1 W P e g s (x iZ - x 6) - v2 W C s f h (x iZ - x 6) from R 7)
    have r8 := mul_pos eS.st0 (show 0 < (l' ε - 1) / st' ε * v1 W P e g s P - v2 W C s f h P from R 8)
    have r9 : 0 < v1 W P e g s P := R 9
    have m1 : ∀ p q : ℝ, (bc' ε - 1) * (q - a' ε / (bc' ε - 1) * p) = (bc' ε - 1) * q - a' ε * p := fun p q => by field_simp
    have m2 : ∀ p q : ℝ, (bc' ε - st' ε) * (-((l' ε - a' ε) / (bc' ε - st' ε)) * p - q) = -((l' ε - a' ε) * p) - (bc' ε - st' ε) * q :=
      fun p q => by field_simp
    have m3 : ∀ p q : ℝ, st' ε * ((l' ε - 1) / st' ε * p - q) = (l' ε - 1) * p - st' ε * q := fun p q => by field_simp
    rw [m1] at r3 r4
    rw [m2] at r5 r6
    rw [m3] at r7 r8
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val, cr, Prod.fst_sub, Prod.snd_sub, sub_self, hC, hP]
    · exact ⟨by linarith only [r1], by linarith only [r0]⟩
    · exact ⟨by linarith only [r3], by linarith only [r2]⟩
    · exact ⟨by linarith only [r5], by linarith only [r4]⟩
    · exact ⟨by linarith only [r7], by linarith only [r6]⟩
    · exact ⟨by linarith only [r9], by linarith only [r8]⟩
  · rw [pv]
    have c1 : 0 < bc' ε * l' ε - a' ε * st' ε := by
      have h1 := mul_lt_mul_of_pos_left eS.al (zero_lt_one.trans eS.bc1)
      have h2 := mul_lt_mul_of_pos_left eS.stbc eS.a0
      linarith only [h1, h2]
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val, cr, Prod.fst_sub, Prod.snd_sub]
    · norm_num
    · linarith only [eS.a0]
    · have h1 := mul_pos (sub_pos.2 eS.bc1) (sub_pos.2 eS.al)
      have h2 := mul_pos eS.a0 (sub_pos.2 eS.stbc)
      linarith only [h1, h2]
    · linarith only [eS.turn]
    · linarith only [eS.st0]
  · have six : ∀ i : Fin 5, ∀ n, ![6, ic, iX, iZ, iP] i = n → ∃ j, n = ![6, ic, iX, iZ, iP] j := fun i n h => ⟨i, h.symm⟩
    rcases cover m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (six 0 _ rfl)
    · exact .inl (six 1 _ rfl)
    · exact .inl (six 2 _ rfl)
    · exact .inl (six 3 _ rfl)
    · exact .inl (six 4 _ rfl)
    · refine .inr ⟨(1 + ε * μ, ε * a), ⟨γh, eH⟩, 0, 1, 2, ?_, ?_, ?_⟩ <;>
        rw [pv] <;> simp only [Matrix.cons_val, cr, Prod.fst_sub, Prod.snd_sub]
      · have := mul_pos ε0 H.a0
        linarith only [this]
      · have := mul_pos ε0 k1
        linarith only [this]
      · linarith only [k2]
    · refine .inr ⟨(y' ε, z' ε), ⟨γy, by rw [eY]; module⟩, ta, tb, tc, t1', t2', t3'⟩

/-! ## The choice of the tilt -/

/-- Two conditions which each hold for at most one number: some number above `T` satisfies none. -/
theorem pick (T : ℝ) (bad : Fin 2 → ℝ → Prop) (one : ∀ m t s, bad m t → bad m s → t = s) : ∃ t : ℝ, T < t ∧ ∀ m, ¬ bad m t := by
  have good : ∃ i : Fin 3, ∀ m, ¬ bad m (T + ((i : ℕ) + 1)) := by
    by_contra! h
    choose f hf using h
    obtain ⟨i, j, ij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
    have h2 := hf j
    rw [← e] at h2
    have k := one _ _ _ (hf i) h2
    exact ij (Fin.ext (Nat.cast_injective (add_right_cancel (add_left_cancel k))))
  obtain ⟨i, hi⟩ := good
  exact ⟨T + ((i : ℕ) + 1), lt_add_of_pos_right T (by positivity), hi⟩

/-- The determinant with the vector `V` vanishes at the view `u` and for the tilt with the number `t`. -/
def Bad (C P u V : ℝ³) (a bc t : ℝ) : Prop := ⟪u, V⟫ = 0 ∧ ⟪(bc - 1 - t) • C + a • P, V⟫ = 0

theorem Bad.one {C P u V : ℝ³} (hD : Minimality.det3 C P u ≠ 0) {a bc t s : ℝ} (a0 : a ≠ 0) (V0 : V ≠ 0) (h1 : Bad C P u V a bc t)
    (h2 : Bad C P u V a bc s) : t = s := by
  obtain ⟨hu, h1⟩ := h1
  have h2 := h2.2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  by_contra ts
  have c : ⟪C, V⟫ = 0 := by
    have : (s - t) * ⟪C, V⟫ = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ts))
  rw [c, mul_zero, zero_add] at h1
  exact V0 (eq_zero_of_inner hD c ((mul_eq_zero.1 h1).resolve_left a0) hu)

theorem Bad.ne_near {C P u V : ℝ³} {a bc t γh : ℝ} (h : ¬ Bad C P u V a bc t) (γ0 : γh ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪u - ε • (γh • ((bc - 1 - t) • C + a • P)), V⟫ ≠ 0 := by
  refine (affine_ne_near (A := ⟪u, V⟫) (B := γh * ⟪(bc - 1 - t) • C + a • P, V⟫) fun k => mul_ne_zero γ0 fun j => h ⟨k, j⟩).mono fun ε k => ?_
  rwa [inner_sub_left, real_inner_smul_left, real_inner_smul_left]

/-- A tilt avoids the zeros of the determinant. -/
theorem good_tilt {C P u V : ℝ³} (hD : Minimality.det3 C P u ≠ 0) {a bc γh : ℝ} (a0 : a ≠ 0) (γ0 : γh ≠ 0) (V0 : V ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪u - ε • (γh • ((bc - 1 - t) • C + a • P)), V⟫ ≠ 0 := by
  obtain ⟨t, t0, h⟩ := pick 0 (fun _ => Bad C P u V a bc) fun _ _ _ => Bad.one hD a0 V0
  exact ⟨t, t0, Bad.ne_near (h 0) γ0⟩

/-! ## The data of the theorem -/

/-- The three vectors of the determinants are not zero. -/
theorem vectors_ne {C P u X Z : ℝ³} (hD : Minimality.det3 C P u ≠ 0) {a bc st l γX γZ : ℝ} (H : Shape a bc st l) (hX : X = a • P + bc • C + γX • u)
    (hZ : Z = l • P + st • C + γZ • u) :
    ⟪X - C, C - P⟫ • (X - P) - ⟪X - C, X - P⟫ • (C - P) ≠ 0 ∧ ⟪Z - P, P⟫ • Z - ⟪Z - P, Z⟫ • P ≠ 0 ∧ ⟪C, Z⟫ • C - ⟪C, C⟫ • Z ≠ 0 := by
  have P0 : P ≠ 0 := fun k => by
    have := (coeffs_zero hD (a := 0) (b := 1) (c := 0) (by rw [k]; module)).2.1
    norm_num at this
  have C0 : C ≠ 0 := fun k => by
    have := (coeffs_zero hD (a := 1) (b := 0) (c := 0) (by rw [k]; module)).1
    norm_num at this
  have XC : X - C ≠ 0 := fun k => by
    have := (coeffs_zero hD (a := bc - 1) (b := a) (c := γX) (by rw [← k, hX]; module)).2.1
    exact H.a0.ne' this
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s, s = ⟪X - C, C - P⟫ := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = ⟪X - C, X - P⟫ := ⟨_, rfl⟩
    rw [← hs, ← ht, hX] at k
    obtain ⟨h1, h2, -⟩ := coeffs_zero hD (a := s * bc - t) (b := s * (a - 1) + t) (c := s * γX) (by rw [← k]; module)
    have s0 : s = 0 := by
      have : s * (a + bc - 1) = 0 := by linear_combination h1 + h2
      exact (mul_eq_zero.1 this).resolve_right (by linarith [H.a0, H.bc1])
    have t0 : t = 0 := by rw [s0] at h1; linarith
    refine XC (inner_self_eq_zero.1 (?_ : ⟪X - C, X - C⟫ = 0))
    have e : X - C = (X - P) - (C - P) := by abel
    calc ⟪X - C, X - C⟫ = ⟪X - C, X - P⟫ - ⟪X - C, C - P⟫ := by rw [← inner_sub_right, ← e]
      _ = 0 := by rw [← hs, ← ht, s0, t0, sub_zero]
  · obtain ⟨s, hs⟩ : ∃ s, s = ⟪Z - P, P⟫ := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = ⟪Z - P, Z⟫ := ⟨_, rfl⟩
    rw [← hs, ← ht, hZ] at k
    obtain ⟨h1, h2, -⟩ := coeffs_zero hD (a := s * st) (b := s * l - t) (c := s * γZ) (by rw [← k]; module)
    have s0 : s = 0 := (mul_eq_zero.1 h1).resolve_right H.st0.ne'
    have t0 : t = 0 := by rw [s0] at h2; linarith
    have ZP : Z - P ≠ 0 := fun j => by
      have := (coeffs_zero hD (a := st) (b := l - 1) (c := γZ) (by rw [← j, hZ]; module)).1
      exact H.st0.ne' this
    refine ZP (inner_self_eq_zero.1 (?_ : ⟪Z - P, Z - P⟫ = 0))
    rw [inner_sub_right, ← hs, ← ht, s0, t0, sub_zero]
  · rw [hZ] at k
    obtain ⟨s, hs⟩ : ∃ s, s = ⟪C, l • P + st • C + γZ • u⟫ := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = ⟪C, C⟫ := ⟨_, rfl⟩
    rw [← hs, ← ht] at k
    obtain ⟨-, h2, -⟩ := coeffs_zero hD (a := s - t * st) (b := -(t * l)) (c := -(t * γZ)) (by rw [← k]; module)
    have : t * l = 0 := by linarith
    exact C0 (inner_self_eq_zero.1 (ht ▸ (mul_eq_zero.1 this).resolve_right H.l0.ne'))

/-- The indices and the coordinates. The basis at the view along `x j - x k` is `C`, `P`, `u`, where `C` is `Q` or `R`. -/
structure Data (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (P Q R : ℝ³) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k
  coords : ∀ o, ![x 3, x 4, x 5] o - x 6 = ∑ l, q o l • (![x 0, x 1, x 2] l - x 6)
  indep : MinimalityExtra.det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0
  hP : P = ![x 0, x 1, x 2] i - x 6
  hQ : Q = ![x 0, x 1, x 2] j - x 6
  hR : R = ![x 0, x 1, x 2] k - x 6
  shape : Shape (q i i) (q i j + q i k) (q k j + q k k) (q k i)
  inside : Inside (q i i) (q i j + q i k) (q k j + q k k) (q k i) (q j j + q j k) (q j i)

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3} {P Q R : ℝ³}

theorem Data.det (D : Data x q i j k P Q R) : Minimality.det3 R P (Q - R) ≠ 0 ∧ Minimality.det3 Q P (Q - R) ≠ 0 := by
  have key : ∀ a b c : ℝ³, Minimality.det3 c a (b - c) = MinimalityExtra.det3 a b c ∧ Minimality.det3 b a (b - c) = MinimalityExtra.det3 a b c
    := fun a b c => by
    constructor <;>
    · simp only [Minimality.det3, Minimality.cross, MinimalityExtra.det3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  have perm : MinimalityExtra.det3 P Q R ≠ 0 := by
    have h := D.indep
    have ij := D.ij
    have jk := D.jk
    have ik := D.ik
    rw [D.hP, D.hQ, D.hR]
    intro z
    apply h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl ij
      | exact absurd rfl jk
      | exact absurd rfl ik
      | (simp only [Fin.reduceFinMk, Matrix.cons_val, MinimalityExtra.det3, PiLp.sub_apply] at z ⊢
         first | linear_combination z | linear_combination -z)
  exact ⟨(key P Q R).1 ▸ perm, (key P Q R).2 ▸ perm⟩

theorem Data.sum (D : Data x q i j k P Q R) (o : Fin 3) : ![x 3, x 4, x 5] o - x 6 = q o i • P + q o j • Q + q o k • R := by
  have h : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (Finset.univ : Finset (Fin 3)) = {i, j, k} := by decide
  rw [D.coords, h i j k D.ij D.jk D.ik, Finset.sum_insert (by simp [D.ij, D.ik]), Finset.sum_insert (by simp [D.jk]), Finset.sum_singleton, D.hP, D.hQ, D.hR,
    add_assoc]

/-- The coordinates in the basis `R`, `P`, `Q - R`. -/
theorem Data.inR (D : Data x q i j k P Q R) (o : Fin 3) : ![x 3, x 4, x 5] o - x 6 = q o i • P + (q o j + q o k) • R + q o j • (Q - R) := by
  rw [D.sum]; module

/-- The coordinates in the basis `Q`, `P`, `Q - R`. -/
theorem Data.inQ (D : Data x q i j k P Q R) (o : Fin 3) : ![x 3, x 4, x 5] o - x 6 = q o i • P + (q o j + q o k) • Q + (-q o k) • (Q - R) := by
  rw [D.sum]; module

/-- The indices of the points. -/
def base : Fin 3 → Fin 7 := ![0, 1, 2]
/-- The indices of the other three points. -/
def top : Fin 3 → Fin 7 := ![3, 4, 5]

theorem x_base (x : Fin 7 → ℝ³) (o : Fin 3) : x (base o) = ![x 0, x 1, x 2] o := by fin_cases o <;> rfl
theorem x_top (x : Fin 7 → ℝ³) (o : Fin 3) : x (top o) = ![x 3, x 4, x 5] o := by fin_cases o <;> rfl

/-- `of_slide` for the corner `R`. -/
theorem Data.throughR (D : Data x q i j k P Q R) {t : ℝ} (t0 : 0 < t)
    (solve : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ W : ℝ³, W = (Q - R) - ε • ((1 : ℝ) • ((q i j + q i k - 1 - t) • R + q i i • P)) →
      ∀ a' bc' st' l' : ℝ, a' = q i i + ε * (q i j * 1 * q i i) → bc' = q i j + q i k + ε * (q i j * 1 * (q i j + q i k - 1 - t)) →
        st' = q k j + q k k + ε * (q k j * 1 * (q i j + q i k - 1 - t)) → l' = q k i + ε * (q k j * 1 * q i i) →
        x (top i) - x 6 = a' • P + bc' • R + q i j • W → x (top k) - x 6 = l' • P + st' • R + q k j • W →
        Shape a' bc' st' l' → Solvable (a' / (bc' - 1)) ((l' - a') / (bc' - st')) ((l' - 1) / st') W P R (x (top i) - x 6) (x (top k) - x 6)) :
    IsLocallyRupert (Finset.univ.image x) := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Function.Injective ![6, base k, top i, top k, base i] := by decide
  have cover : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ∀ m, m = 6 ∨ m = base k ∨ m = top i ∨ m = top k ∨ m = base i ∨ m = base j ∨ m = top j := by decide
  refine of_slide x R P (Q - R) D.det.1 D.shape D.inside t0 (γX := q i j) (γZ := q k j) (γy := q j j) (γh := 1) (one_mul 1) (base k) (top i) (top k) (base i)
    (base j) (top j) (inj i j k D.ij D.jk D.ik) (cover i j k D.ij D.jk D.ik) ?_ ?_ ?_ ?_ ?_ ?_ solve
  · rw [x_base x, D.hR]
  · rw [x_base x, D.hP]
  · rw [x_top x]; exact D.inR i
  · rw [x_top x]; exact D.inR k
  · rw [x_base x, ← D.hQ]; module
  · rw [x_top x]; exact D.inR j

/-- `of_slide` for the corner `Q`. -/
theorem Data.throughQ (D : Data x q i j k P Q R) {t : ℝ} (t0 : 0 < t)
    (solve : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ W : ℝ³, W = (Q - R) - ε • ((-1 : ℝ) • ((q i j + q i k - 1 - t) • Q + q i i • P)) →
      ∀ a' bc' st' l' : ℝ, a' = q i i + ε * (-q i k * -1 * q i i) → bc' = q i j + q i k + ε * (-q i k * -1 * (q i j + q i k - 1 - t)) →
        st' = q k j + q k k + ε * (-q k k * -1 * (q i j + q i k - 1 - t)) → l' = q k i + ε * (-q k k * -1 * q i i) →
        x (top i) - x 6 = a' • P + bc' • Q + (-q i k) • W → x (top k) - x 6 = l' • P + st' • Q + (-q k k) • W →
        Shape a' bc' st' l' → Solvable (a' / (bc' - 1)) ((l' - a') / (bc' - st')) ((l' - 1) / st') W P Q (x (top i) - x 6) (x (top k) - x 6)) :
    IsLocallyRupert (Finset.univ.image x) := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Function.Injective ![6, base j, top i, top k, base i] := by decide
  have cover : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      ∀ m, m = 6 ∨ m = base j ∨ m = top i ∨ m = top k ∨ m = base i ∨ m = base k ∨ m = top j := by decide
  refine of_slide x Q P (Q - R) D.det.2 D.shape D.inside t0 (γX := -q i k) (γZ := -q k k) (γy := -q j k) (γh := -1) (by norm_num) (base j) (top i) (top k)
    (base i) (base k) (top j) (inj i j k D.ij D.jk D.ik) (cover i j k D.ij D.jk D.ik) ?_ ?_ ?_ ?_ ?_ ?_ solve
  · rw [x_base x, D.hQ]
  · rw [x_base x, D.hP]
  · rw [x_top x]; exact D.inQ i
  · rw [x_top x]; exact D.inQ k
  · rw [x_base x, ← D.hR]; module
  · rw [x_top x]; exact D.inQ j

/-- A strict inequality between continuous functions stays. -/
theorem ev_lt {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t :=
  (cf.continuousAt.eventually_lt cg.continuousAt h).filter_mono nhdsWithin_le_nhds

/-! ## The theorems -/

/-- **`R` is the corner.** -/
theorem case_A (D : Data x q i j k P Q R) (mA : (q k i - 1) / (q k j + q k k) < q i i / (q i j + q i k - 1))
    (p0 : 0 < ⟪Q - R, P⟫) (px : ⟪Q - R, P⟫ < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (pz : ⟪Q - R, P⟫ < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫)
    (rp : ⟪Q - R, R⟫ < ⟪Q - R, P⟫) : IsLocallyRupert (Finset.univ.image x) := by
  have V := (vectors_ne D.det.1 D.shape (D.inR i) (D.inR k)).1
  obtain ⟨t, t0, ht⟩ := good_tilt D.det.1 (bc := q i j + q i k) D.shape.a0.ne' one_ne_zero V
  have H := D.shape
  have d1 : q i j + q i k - 1 ≠ 0 := (sub_pos.2 H.bc1).ne'
  have d2 : q k j + q k k ≠ 0 := H.st0.ne'
  refine D.throughR t0 ?_
  obtain ⟨W, hW⟩ : ∃ f : ℝ → ℝ³, f = fun ε => (Q - R) - ε • ((1 : ℝ) • ((q i j + q i k - 1 - t) • R + q i i • P)) := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : W 0 = Q - R := by rw [hW]; simp
  have ci : ∀ B : ℝ³, Continuous fun ε => ⟪W ε, B⟫ := fun B => cW.inner continuous_const
  have cm : ContinuousAt (fun ε : ℝ => (q k i + ε * (q k j * 1 * q i i) - 1) / (q k j + q k k + ε * (q k j * 1 * (q i j + q i k - 1 - t)))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d2)
  have cA : ContinuousAt (fun ε : ℝ => (q i i + ε * (q i j * 1 * q i i)) / (q i j + q i k + ε * (q i j * 1 * (q i j + q i k - 1 - t)) - 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d1)
  have e1 := (cm.eventually_lt cA (by simpa using mA)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e2 := ev_lt (f := fun _ => 0) (g := fun ε => ⟪W ε, P⟫) continuous_const (ci P) (by simpa only [W0] using p0)
  have e3 := ev_lt (ci P) (ci (![x 3, x 4, x 5] i - x 6)) (by simpa only [W0] using px)
  have e4 := ev_lt (ci P) (ci (![x 3, x 4, x 5] k - x 6)) (by simpa only [W0] using pz)
  have e5 := ev_lt (ci R) (ci P) (by simpa only [W0] using rp)
  filter_upwards [ht, e1, e2, e3, e4, e5] with ε h0 h1 h2 h3 h4 h5 W' hW' a' bc' st' l' ea ebc est el eX eZ S
  have eW : W' = W ε := by rw [hW', hW]
  rw [← hW'] at h0
  rw [← ea, ← ebc, ← est, ← el] at h1
  rw [← eW] at h2 h3 h4 h5
  rw [← x_top x] at h3 h4
  refine slideR eX S.a0 S.bc1 S.K0 h1 h2 h3 h4 h5 ?_
  simp only [x_top]; exact h0

/-- **`Q` is the corner, and `x i` is below the tip.** -/
theorem case_B (D : Data x q i j k P Q R) (m0 : (q k i - 1) / (q k j + q k k) < 0) (p0 : ⟪Q - R, P⟫ < 0)
    (x0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (z0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫) (q0 : 0 < ⟪Q - R, Q⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have V := (vectors_ne D.det.2 D.shape (D.inQ i) (D.inQ k)).2.1
  obtain ⟨t, t0, ht⟩ := good_tilt D.det.2 (bc := q i j + q i k) D.shape.a0.ne' (show (-1 : ℝ) ≠ 0 by norm_num) V
  have H := D.shape
  have d2 : q k j + q k k ≠ 0 := H.st0.ne'
  refine D.throughQ t0 ?_
  obtain ⟨W, hW⟩ : ∃ f : ℝ → ℝ³, f = fun ε => (Q - R) - ε • ((-1 : ℝ) • ((q i j + q i k - 1 - t) • Q + q i i • P)) := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : W 0 = Q - R := by rw [hW]; simp
  have ci : ∀ B : ℝ³, Continuous fun ε => ⟪W ε, B⟫ := fun B => cW.inner continuous_const
  have cm : ContinuousAt (fun ε : ℝ => (q k i + ε * (-q k k * -1 * q i i) - 1) / (q k j + q k k + ε * (-q k k * -1 * (q i j + q i k - 1 - t)))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d2)
  have e1 := (cm.eventually_lt_const (u := 0) (by simpa using m0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e2 := ev_lt (g := fun _ => 0) (ci P) continuous_const (by simpa only [W0] using p0)
  have e3 := ev_lt (f := fun _ => 0) (g := fun ε => ⟪W ε, ![x 3, x 4, x 5] i - x 6⟫) continuous_const (ci _) (by simpa only [W0] using x0)
  have e4 := ev_lt (f := fun _ => 0) (g := fun ε => ⟪W ε, ![x 3, x 4, x 5] k - x 6⟫) continuous_const (ci _) (by simpa only [W0] using z0)
  have e5 := ev_lt (f := fun _ => 0) (g := fun ε => ⟪W ε, Q⟫) continuous_const (ci _) (by simpa only [W0] using q0)
  filter_upwards [ht, e1, e2, e3, e4, e5] with ε h0 h1 h2 h3 h4 h5 W' hW' a' bc' st' l' ea ebc est el eX eZ S
  have eW : W' = W ε := by rw [hW', hW]
  rw [← hW'] at h0
  rw [← est, ← el] at h1
  rw [← eW] at h2 h3 h4 h5
  rw [← x_top x] at h3 h4
  refine slideQ eZ S.st0 rfl S.A0 S.Km h1 h2 h3 h4 h5 ?_
  simp only [x_top]; exact h0

/-- **`Q` is the corner, and the motion stops `x (3 + k)`.** -/
theorem case_C (D : Data x q i j k P Q R) (m0 : 0 < (q k i - 1) / (q k j + q k k))
    (z0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫) (pz : ⟪Q - R, P⟫ < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫)
    (zx : ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫ < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (zq : ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫ < ⟪Q - R, Q⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have V := (vectors_ne D.det.2 D.shape (D.inQ i) (D.inQ k)).2.2
  obtain ⟨t, t0, ht⟩ := good_tilt D.det.2 (bc := q i j + q i k) D.shape.a0.ne' (show (-1 : ℝ) ≠ 0 by norm_num) V
  have H := D.shape
  have d2 : q k j + q k k ≠ 0 := H.st0.ne'
  refine D.throughQ t0 ?_
  obtain ⟨W, hW⟩ : ∃ f : ℝ → ℝ³, f = fun ε => (Q - R) - ε • ((-1 : ℝ) • ((q i j + q i k - 1 - t) • Q + q i i • P)) := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : W 0 = Q - R := by rw [hW]; simp
  have ci : ∀ B : ℝ³, Continuous fun ε => ⟪W ε, B⟫ := fun B => cW.inner continuous_const
  have cm : ContinuousAt (fun ε : ℝ => (q k i + ε * (-q k k * -1 * q i i) - 1) / (q k j + q k k + ε * (-q k k * -1 * (q i j + q i k - 1 - t)))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d2)
  have e1 := (cm.eventually_const_lt (u := 0) (by simpa using m0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e2 := ev_lt (f := fun _ => 0) (g := fun ε => ⟪W ε, ![x 3, x 4, x 5] k - x 6⟫) continuous_const (ci _) (by simpa only [W0] using z0)
  have e3 := ev_lt (ci P) (ci (![x 3, x 4, x 5] k - x 6)) (by simpa only [W0] using pz)
  have e4 := ev_lt (ci (![x 3, x 4, x 5] k - x 6)) (ci (![x 3, x 4, x 5] i - x 6)) (by simpa only [W0] using zx)
  have e5 := ev_lt (ci (![x 3, x 4, x 5] k - x 6)) (ci Q) (by simpa only [W0] using zq)
  filter_upwards [ht, e1, e2, e3, e4, e5] with ε h0 h1 h2 h3 h4 h5 W' hW' a' bc' st' l' ea ebc est el eX eZ S
  have eW : W' = W ε := by rw [hW', hW]
  rw [← hW'] at h0
  rw [← est, ← el] at h1
  rw [← eW] at h2 h3 h4 h5
  rw [← x_top x] at h2 h3 h4 h5
  rw [← x_top x] at h4
  refine slideZ S.A0 S.K0 h1 h2 h3 h4 h5 ?_
  simp only [x_top]; exact h0

/-- **`x i` at the height of the tip.** -/
theorem case_B0 (D : Data x q i j k P Q R) (m0 : (q k i - 1) / (q k j + q k k) < 0) (p0 : ⟪Q - R, P⟫ = 0) (PQ : ⟪P, Q⟫ < 0)
    (x0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (z0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫) (q0 : 0 < ⟪Q - R, Q⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have H := D.shape
  rw [← x_top x] at x0 z0
  obtain ⟨e, g, s, f, h, r⟩ := slideLevel (W := Q - R) (P := P) (C := Q) (X := x (top i) - x 6) (Z := x (top k) - x 6) H.A0 H.Km m0 p0 PQ
    x0 z0 q0
  refine D.throughQ one_pos ?_
  have d1 : q i j + q i k - 1 ≠ 0 := (sub_pos.2 H.bc1).ne'
  have d2 : q k j + q k k ≠ 0 := H.st0.ne'
  have d3 : q i j + q i k - (q k j + q k k) ≠ 0 := (sub_pos.2 H.stbc).ne'
  obtain ⟨W, hW⟩ : ∃ f : ℝ → ℝ³, f = fun ε => (Q - R) - ε • ((-1 : ℝ) • ((q i j + q i k - 1 - 1) • Q + q i i • P)) := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : W 0 = Q - R := by rw [hW]; simp
  obtain ⟨a', ha'⟩ : ∃ f : ℝ → ℝ, f = fun ε => q i i + ε * (-q i k * -1 * q i i) := ⟨_, rfl⟩
  obtain ⟨bc', hbc'⟩ : ∃ f : ℝ → ℝ, f = fun ε => q i j + q i k + ε * (-q i k * -1 * (q i j + q i k - 1 - 1)) := ⟨_, rfl⟩
  obtain ⟨st', hst'⟩ : ∃ f : ℝ → ℝ, f = fun ε => q k j + q k k + ε * (-q k k * -1 * (q i j + q i k - 1 - 1)) := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ f : ℝ → ℝ, f = fun ε => q k i + ε * (-q k k * -1 * q i i) := ⟨_, rfl⟩
  have ca : ContinuousAt a' 0 := by rw [ha']; fun_prop
  have cbc : ContinuousAt bc' 0 := by rw [hbc']; fun_prop
  have cst : ContinuousAt st' 0 := by rw [hst']; fun_prop
  have cl : ContinuousAt l' 0 := by rw [hl']; fun_prop
  have a0 : a' 0 = q i i := by rw [ha']; simp
  have bc0 : bc' 0 = q i j + q i k := by rw [hbc']; simp
  have st0 : st' 0 = q k j + q k k := by rw [hst']; simp
  have l0 : l' 0 = q k i := by rw [hl']; simp
  have cA : ContinuousAt (fun ε => a' ε / (bc' ε - 1)) 0 := ca.div (cbc.sub continuousAt_const) (by simpa only [bc0] using d1)
  have cK : ContinuousAt (fun ε => (l' ε - a' ε) / (bc' ε - st' ε)) 0 := (cl.sub ca).div (cbc.sub cst) (by simpa only [bc0, st0] using d3)
  have cm : ContinuousAt (fun ε => (l' ε - 1) / st' ε) 0 := (cl.sub continuousAt_const).div cst (by simpa only [st0] using d2)
  have ci : ∀ B : ℝ³, ContinuousAt (fun ε => ⟪W ε, B⟫) 0 := fun B => (cW.inner continuous_const).continuousAt
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n,
      0 < rows (a' ε / (bc' ε - 1)) ((l' ε - a' ε) / (bc' ε - st' ε)) ((l' ε - 1) / st' ε) (W ε) P Q (x (top i) - x 6) (x (top k) - x 6) e g s f h n := by
    refine eventually_all.2 fun n => ?_
    refine pos_near ?_ (by simpa only [a0, bc0, st0, l0, W0] using r n)
    have c1 : ∀ B : ℝ³, ContinuousAt (fun ε => v1 (W ε) P e g s B) 0
      := fun B => (continuousAt_const.add (continuousAt_const.mul (ci B))).add continuousAt_const
    have c2 : ∀ B : ℝ³, ContinuousAt (fun ε => v2 (W ε) Q s f h B) 0
      := fun B => (continuousAt_const.add (continuousAt_const.mul (ci B))).sub continuousAt_const
    fin_cases n <;> simp only [rows, Fin.reduceFinMk, Matrix.cons_val]
    exacts [c1 _, c2 _, c2 _, (c2 _).sub (cA.mul (c1 _)), (c2 _).sub (cA.mul (c1 _)), (cK.neg.mul (c1 _)).sub (c2 _), (cK.neg.mul (c1 _)).sub (c2 _),
      (cm.mul (c1 _)).sub (c2 _), (cm.mul (c1 _)).sub (c2 _), c1 _]
  filter_upwards [ev] with ε h0 W' hW' a'' bc'' st'' l'' ea ebc est el eX eZ S
  have eW : W' = W ε := by rw [hW', hW]
  have e1 : a'' = a' ε := by rw [ea, ha']
  have e2 : bc'' = bc' ε := by rw [ebc, hbc']
  have e3 : st'' = st' ε := by rw [est, hst']
  have e4 : l'' = l' ε := by rw [el, hl']
  rw [eW, e1, e2, e3, e4]
  exact ⟨e, g, s, f, h, h0⟩

/-- **`x i` at the height of the tip, and `x i - x 6` at an acute angle to `Q`.** A tilt with `R` as the corner makes `x i` higher than the tip. -/
theorem case_A0 (D : Data x q i j k P Q R) (mA : (q k i - 1) / (q k j + q k k) < q i i / (q i j + q i k - 1)) (p : ⟪Q - R, P⟫ = 0) (c : 0 < ⟪P, Q⟫)
    (r0 : ⟪Q - R, R⟫ < 0) (x0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (z0 : 0 < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have H := D.shape
  have RP : ⟪R, P⟫ = ⟪P, Q⟫ := by rw [inner_sub_left, real_inner_comm P Q] at p; linarith
  have VR := (vectors_ne D.det.1 D.shape (D.inR i) (D.inR k)).1
  have PP : 0 ≤ ⟪P, P⟫ := real_inner_self_nonneg
  obtain ⟨T, hT⟩ : ∃ T, T = (q i j + q i k - 1) + q i i * ⟪P, P⟫ / ⟪P, Q⟫ := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by
    rw [hT]; exact add_nonneg (sub_pos.2 H.bc1).le (div_nonneg (mul_nonneg H.a0.le PP) c.le)
  obtain ⟨t, tT, hn⟩ := pick T (fun _ => Bad R P (Q - R) _ (q i i) (q i j + q i k)) fun _ _ _ => Bad.one D.det.1 H.a0.ne' VR
  have t0 : 0 < t := T0.trans_lt tT
  have nR := Bad.ne_near (hn 0) one_ne_zero
  have neg : ⟪(q i j + q i k - 1 - t) • R + q i i • P, P⟫ < 0 := by
    have h : q i i * ⟪P, P⟫ / ⟪P, Q⟫ < t - (q i j + q i k - 1) := by rw [hT] at tT; linarith
    rw [div_lt_iff₀ c] at h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, RP]
    linarith
  have d2 : q k j + q k k ≠ 0 := H.st0.ne'
  have d1 : q i j + q i k - 1 ≠ 0 := (sub_pos.2 H.bc1).ne'
  refine D.throughR t0 ?_
  obtain ⟨W, hW⟩ : ∃ f : ℝ → ℝ³, f = fun ε => (Q - R) - ε • ((1 : ℝ) • ((q i j + q i k - 1 - t) • R + q i i • P)) := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : W 0 = Q - R := by rw [hW]; simp
  have ci : ∀ B : ℝ³, Continuous fun ε => ⟪W ε, B⟫ := fun B => cW.inner continuous_const
  have cm : ContinuousAt (fun ε : ℝ => (q k i + ε * (q k j * 1 * q i i) - 1) / (q k j + q k k + ε * (q k j * 1 * (q i j + q i k - 1 - t)))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d2)
  have cA : ContinuousAt (fun ε : ℝ => (q i i + ε * (q i j * 1 * q i i)) / (q i j + q i k + ε * (q i j * 1 * (q i j + q i k - 1 - t)) - 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using d1)
  have e1 := (cm.eventually_lt cA (by simpa using mA)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e3 := ev_lt (ci P) (ci (![x 3, x 4, x 5] i - x 6)) (by simpa only [W0, p] using x0)
  have e4 := ev_lt (ci P) (ci (![x 3, x 4, x 5] k - x 6)) (by simpa only [W0, p] using z0)
  have e5 := ev_lt (ci R) (ci P) (by simpa only [W0, p] using r0)
  have eP : ∀ ε : ℝ, 0 < ε → 0 < ⟪W ε, P⟫ := fun ε ε0 => by
    rw [hW]; dsimp only
    rw [one_smul, inner_sub_left, real_inner_smul_left, p, zero_sub, ← mul_neg]
    exact mul_pos ε0 (neg_pos.2 neg)
  filter_upwards [self_mem_nhdsWithin, nR, e1, e3, e4, e5] with ε ε0 h0 h1 h3 h4 h5 W' hW' a' bc' st' l' ea ebc est el eX eZ S
  have eW : W' = W ε := by rw [hW', hW]
  rw [← ea, ← ebc, ← est, ← el] at h1
  have h2 := eP ε ε0
  rw [← hW'] at h0
  rw [← eW] at h2 h3 h4 h5
  rw [← x_top x] at h3 h4
  refine slideR eX S.a0 S.bc1 S.K0 h1 h2 h3 h4 h5 ?_
  simp only [x_top]; exact h0

/-- **One statement for `R` above and below.** `Q` is above the tip and `R` below, and `x (3 + i)`, `x (3 + k)` are above the tip and above `x i`.
If `x i` is at the height of the tip,\nthen `x i - x 6` must not be perpendicular to `Q`. -/
theorem case_cor (D : Data x q i j k P Q R) (mA : (q k i - 1) / (q k j + q k k) < q i i / (q i j + q i k - 1))
    (pm : 0 < ⟪Q - R, P⟫ ∨ (q k i - 1) / (q k j + q k k) < 0) (perp : ⟪Q - R, P⟫ = 0 → ⟪P, Q⟫ ≠ 0) (q0 : 0 < ⟪Q - R, Q⟫) (r0 : ⟪Q - R, R⟫ < 0)
    (x0 : max 0 ⟪Q - R, P⟫ < ⟪Q - R, ![x 3, x 4, x 5] i - x 6⟫) (z0 : max 0 ⟪Q - R, P⟫ < ⟪Q - R, ![x 3, x 4, x 5] k - x 6⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  rw [max_lt_iff] at x0 z0
  rcases lt_trichotomy (⟪Q - R, P⟫) 0 with p | p | p
  · exact case_B D (pm.resolve_left (not_lt.2 p.le)) p x0.1 z0.1 q0
  swap
  · exact case_A D mA p x0.2 z0.2 (r0.trans p)
  have m0 : (q k i - 1) / (q k j + q k k) < 0 := pm.resolve_left (by rw [p]; exact lt_irrefl 0)
  rcases lt_or_gt_of_ne (perp p) with c | c
  · exact case_B0 D m0 p c x0.1 z0.1 q0
  · exact case_A0 D mA p c r0 x0.1 z0.1

/-! ## Exact examples -/

/-- Coordinates of the example for `R` as the corner. -/
noncomputable def exA : Fin 7 → ℝ³ :=
  ![!₂[-3, 5, -6], !₂[-9, 1, -2], !₂[8, -6, 7], !₂[-133/20, -31/20, 11/20], !₂[1, 13/10, -17/10], !₂[-293/20, 17/4, -13/2], !₂[0, 0, 0]]
/-- The example for `Q` as the corner with `x i` below the tip. -/
noncomputable def exB : Fin 7 → ℝ³ :=
  ![!₂[1, 2, -6], !₂[-6, -8, 5], !₂[5, -2, 2], !₂[-17/10, -41/5, 47/10], !₂[93/20, -11/10, -83/10], !₂[1/20, -9/2, -43/10], !₂[0, 0, 0]]
/-- The example for `Q` as the corner with `x (3 + k)` at rest. -/
noncomputable def exC : Fin 7 → ℝ³ :=
  ![!₂[2, 6, 2], !₂[1, 8, -3], !₂[-7, -4, 6], !₂[-12, 43/5, 137/20], !₂[-47/4, 12/5, 10], !₂[-63/10, 38/5, 23/4], !₂[0, 0, 0]]

noncomputable def qA : Fin 3 → Fin 3 → ℝ := ![![11/20, 7/5, 19/20], ![17/20, 1/20, 1/2], ![1, 33/20, 2/5]]
noncomputable def qB : Fin 3 → Fin 3 → ℝ := ![![1/5, 9/10, 7/10], ![41/20, 2/5, 1], ![8/5, 4/5, 13/20]]
noncomputable def qC : Fin 3 → Fin 3 → ℝ := ![![1/5, 39/20, 41/20], ![1/2, 9/10, 39/20], ![7/10, 21/20, 5/4]]

/-- Evaluates the coordinates of an example. -/
local macro "nums" : tactic => `(tactic|
  (simp only [exA, exB, exC, qA, qB, qC, MinimalityExtra.det3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
   norm_num))

theorem exA_data : Data exA qA 2 1 0 (exA 2 - exA 6) (exA 1 - exA 6) (exA 0 - exA 6) where
  ij := by decide
  jk := by decide
  ik := by decide
  coords o := by
    ext c
    fin_cases o <;> fin_cases c <;> simp [exA, qA, Fin.sum_univ_three] <;> norm_num
  indep := by nums
  hP := rfl
  hQ := rfl
  hR := rfl
  shape := by constructor <;> nums
  inside := by constructor <;> nums

theorem exB_data : Data exB qB 1 0 2 (exB 1 - exB 6) (exB 0 - exB 6) (exB 2 - exB 6) where
  ij := by decide
  jk := by decide
  ik := by decide
  coords o := by
    ext c
    fin_cases o <;> fin_cases c <;> simp [exB, qB, Fin.sum_univ_three] <;> norm_num
  indep := by nums
  hP := rfl
  hQ := rfl
  hR := rfl
  shape := by constructor <;> nums
  inside := by constructor <;> nums

theorem exC_data : Data exC qC 1 2 0 (exC 1 - exC 6) (exC 2 - exC 6) (exC 0 - exC 6) where
  ij := by decide
  jk := by decide
  ik := by decide
  coords o := by
    ext c
    fin_cases o <;> fin_cases c <;> simp [exC, qC, Fin.sum_univ_three] <;> norm_num
  indep := by nums
  hP := rfl
  hQ := rfl
  hR := rfl
  shape := by constructor <;> nums
  inside := by constructor <;> nums

theorem exA_isLocallyRupert : IsLocallyRupert (Finset.univ.image exA) := by
  refine case_A exA_data ?_ ?_ ?_ ?_ ?_ <;> nums

theorem exB_isLocallyRupert : IsLocallyRupert (Finset.univ.image exB) := by
  refine case_B exB_data ?_ ?_ ?_ ?_ ?_ <;> nums

theorem exC_isLocallyRupert : IsLocallyRupert (Finset.univ.image exC) := by
  refine case_C exC_data ?_ ?_ ?_ ?_ ?_ <;> nums

end MinimalityExtra.ThreeSlides
