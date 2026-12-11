module

public import Mathlib
public import Minimality.HiddenApexOB1
public import MinimalityExtra.RupertStable
public import Minimality.ThinCases
public import Pipeline.Similarity

@[expose] public section

/-! Euclidean Lemma HA (hidden apex) at an OB1 corner, from the Gram-algebra form in HiddenApexOB1. -/
namespace CapKOB1
open HiddenApexOB1


/-- coordinate determinant of three vectors -/
def D3ob (u0 u1 u2 : ℝ³) : ℝ :=
  u0 0 * (u1 1 * u2 2 - u1 2 * u2 1) - u0 1 * (u1 0 * u2 2 - u1 2 * u2 0)
    + u0 2 * (u1 0 * u2 1 - u1 1 * u2 0)

theorem inner3c (u v : ℝ³) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem D3ob_ne (u0 u1 u2 : ℝ³) (h : LinearIndependent ℝ ![u0, u1, u2]) : D3ob u0 u1 u2 ≠ 0 := by
  intro hD
  have h2 : LinearIndependent ℝ (fun i => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (![u0, u1, u2] i)) :=
    h.map' _ (LinearEquiv.ker _)
  have h3 := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of fun i =>
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (![u0, u1, u2] i))).1 h2
  rw [Matrix.isUnit_iff_isUnit_det] at h3
  have := h3.ne_zero
  apply this
  rw [Matrix.det_fin_three]
  simp [D3ob] at hD ⊢
  linarith

theorem comb_sq (u0 u1 u2 : ℝ³) (y0 y1 y2 : ℝ) :
    ‖y0 • u0 + y1 • u1 + y2 • u2‖ ^ 2 =
      qf (inner ℝ u0 u0) (inner ℝ u1 u1) (inner ℝ u2 u2) (inner ℝ u0 u1) (inner ℝ u0 u2)
        (inner ℝ u1 u2) y0 y1 y2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [qf, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u0 u1, real_inner_comm u0 u2, real_inner_comm u1 u2]
  ring

theorem sos3 {a b c : ℝ} (h : a^2 + b^2 + c^2 ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

theorem ob1_of_edges (u0 u1 u2 : ℝ³) (hD : D3ob u0 u1 u2 ≠ 0)
    (hp : inner ℝ u0 u1 ≤ 0) (hq : inner ℝ u0 u2 ≤ 0) (hr : inner ℝ u1 u2 ≤ 0) :
    OB1 (inner ℝ u0 u0) (inner ℝ u1 u1) (inner ℝ u2 u2) (inner ℝ u0 u1) (inner ℝ u0 u2)
      (inner ℝ u1 u2) := by
  simp only [inner3c] at *
  have hdet : det (u0 0 * u0 0 + u0 1 * u0 1 + u0 2 * u0 2) (u1 0 * u1 0 + u1 1 * u1 1 + u1 2 * u1 2)
      (u2 0 * u2 0 + u2 1 * u2 1 + u2 2 * u2 2) (u0 0 * u1 0 + u0 1 * u1 1 + u0 2 * u1 2)
      (u0 0 * u2 0 + u0 1 * u2 1 + u0 2 * u2 2) (u1 0 * u2 0 + u1 1 * u2 1 + u1 2 * u2 2)
      = (D3ob u0 u1 u2) ^ 2 := by unfold det D3ob; ring
  have hD2 : 0 < D3ob u0 u1 u2 ^ 2 := by positivity
  have nz : ∀ v : ℝ³, D3ob u0 u1 u2 ≠ 0 → (v = u0 ∨ v = u1 ∨ v = u2) → 0 < v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    intro v hD hv
    by_contra hc
    obtain ⟨h0, h1, h2⟩ := sos3 (a := v 0) (b := v 1) (c := v 2) (by nlinarith)
    apply hD
    rcases hv with rfl | rfl | rfl <;> simp [D3ob, h0, h1, h2]
  refine ⟨nz u0 hD (Or.inl rfl), nz u1 hD (Or.inr (Or.inl rfl)), nz u2 hD (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_, hp, hq, hr⟩
  · by_contra hc
    obtain ⟨e0, e1, e2⟩ := sos3 (a := u1 1 * u2 2 - u1 2 * u2 1) (b := u1 0 * u2 2 - u1 2 * u2 0)
      (c := u1 0 * u2 1 - u1 1 * u2 0) (by nlinarith)
    apply hD; unfold D3ob
    linear_combination (u0 0) * e0 - (u0 1) * e1 + (u0 2) * e2
  · by_contra hc
    obtain ⟨e0, e1, e2⟩ := sos3 (a := u0 1 * u2 2 - u0 2 * u2 1) (b := u0 0 * u2 2 - u0 2 * u2 0)
      (c := u0 0 * u2 1 - u0 1 * u2 0) (by nlinarith)
    apply hD; unfold D3ob
    linear_combination (-(u1 0)) * e0 + (u1 1) * e1 + (-(u1 2)) * e2
  · by_contra hc
    obtain ⟨e0, e1, e2⟩ := sos3 (a := u0 1 * u1 2 - u0 2 * u1 1) (b := u0 0 * u1 2 - u0 2 * u1 0)
      (c := u0 0 * u1 1 - u0 1 * u1 0) (by nlinarith)
    apply hD; unfold D3ob
    linear_combination (u2 0) * e0 + (-(u2 1)) * e1 + (u2 2) * e2
  · rw [hdet]; exact hD2


/-- the apex height `h1` of the corner `o` over the plane of `e0 e1 e2` (G-height, Gram of the edges) -/
noncomputable def hApex (u0 u1 u2 : ℝ³) : ℝ :=
  h1 (inner ℝ u0 u0) (inner ℝ u1 u1) (inner ℝ u2 u2) (inner ℝ u0 u1) (inner ℝ u0 u2) (inner ℝ u1 u2)

theorem cramerOB1 (u0 u1 u2 : ℝ³) (hD : D3ob u0 u1 u2 ≠ 0) (w : ℝ³) :
    w = (D3ob w u1 u2 / D3ob u0 u1 u2) • u0 + (D3ob u0 w u2 / D3ob u0 u1 u2) • u1
      + (D3ob u0 u1 w / D3ob u0 u1 u2) • u2 := by
  have key : ∀ i : Fin 3, D3ob u0 u1 u2 * w i = D3ob w u1 u2 * u0 i + D3ob u0 w u2 * u1 i
      + D3ob u0 u1 w * u2 i := by
    intro i; fin_cases i <;> simp only [D3ob, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have := key i
  field_simp
  linarith

/-- Euclidean HA-C: every vector `w` has edge coordinates `y` with `h1 |y_k| <= |w|`. -/
theorem euclid_HA_coord (u0 u1 u2 : ℝ³) (hD : D3ob u0 u1 u2 ≠ 0)
    (hp : inner ℝ u0 u1 ≤ 0) (hq : inner ℝ u0 u2 ≤ 0) (hr : inner ℝ u1 u2 ≤ 0) (w : ℝ³) :
    ∃ y0 y1 y2 : ℝ, w = y0 • u0 + y1 • u1 + y2 • u2 ∧
      hApex u0 u1 u2 * |y0| ≤ ‖w‖ ∧ hApex u0 u1 u2 * |y1| ≤ ‖w‖ ∧ hApex u0 u1 u2 * |y2| ≤ ‖w‖ := by
  have hO := ob1_of_edges u0 u1 u2 hD hp hq hr
  refine ⟨_, _, _, cramerOB1 u0 u1 u2 hD w, ?_⟩
  have hw := cramerOB1 u0 u1 u2 hD w
  have hn : ‖w‖ = Real.sqrt (qf (inner ℝ u0 u0) (inner ℝ u1 u1) (inner ℝ u2 u2) (inner ℝ u0 u1)
      (inner ℝ u0 u2) (inner ℝ u1 u2) (D3ob w u1 u2 / D3ob u0 u1 u2) (D3ob u0 w u2 / D3ob u0 u1 u2)
      (D3ob u0 u1 w / D3ob u0 u1 u2)) := by
    rw [← comb_sq, ← hw, Real.sqrt_sq (norm_nonneg _)]
  rw [hn]
  exact h1_mul_abs_le hO _ _ _

/-- Euclidean HA-A/B: the apex `o` of an OB1 corner (edges to `e0 e1 e2`, pairwise non-acute, independent)
is within `hApex` of the convex hull of `e0 e1 e2`. -/
theorem euclid_HA_hull (o e0 e1 e2 : ℝ³) (hD : D3ob (e0 - o) (e1 - o) (e2 - o) ≠ 0)
    (hp : inner ℝ (e0 - o) (e1 - o) ≤ 0) (hq : inner ℝ (e0 - o) (e2 - o) ≤ 0)
    (hr : inner ℝ (e1 - o) (e2 - o) ≤ 0) {S : Set ℝ³} (h0 : e0 ∈ S) (h1' : e1 ∈ S) (h2 : e2 ∈ S) :
    ∃ q ∈ convexHull ℝ S, dist o q ≤ hApex (e0 - o) (e1 - o) (e2 - o) := by
  have hO := ob1_of_edges _ _ _ hD hp hq hr
  obtain ⟨f0, f1, f2, n0, n1, n2, hs, hq2⟩ := HA_B hO
  refine ⟨f0 • e0 + f1 • e1 + f2 • e2, ?_, ?_⟩
  · have hc := convex_convexHull ℝ S
    have m0 := subset_convexHull ℝ S h0
    have m1 := subset_convexHull ℝ S h1'
    have m2 := subset_convexHull ℝ S h2
    have := hc.sum_mem (t := Finset.univ) (w := ![f0, f1, f2]) (z := ![e0, e1, e2])
      (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
      (by intro i _; fin_cases i <;> simpa)
    simpa [Fin.sum_univ_three] using this
  · have e : o - (f0 • e0 + f1 • e1 + f2 • e2) = -(f0 • (e0 - o) + f1 • (e1 - o) + f2 • (e2 - o)) := by
      have : o = (f0 + f1 + f2) • o := by rw [hs, one_smul]
      rw [smul_sub, smul_sub, smul_sub]
      conv_lhs => rw [this]
      simp only [add_smul]; abel
    rw [dist_eq_norm, e, norm_neg]
    have hn : ‖f0 • (e0 - o) + f1 • (e1 - o) + f2 • (e2 - o)‖ = Real.sqrt (qf (inner ℝ (e0 - o) (e0 - o))
        (inner ℝ (e1 - o) (e1 - o)) (inner ℝ (e2 - o) (e2 - o)) (inner ℝ (e0 - o) (e1 - o))
        (inner ℝ (e0 - o) (e2 - o)) (inner ℝ (e1 - o) (e2 - o)) f0 f1 f2) := by
      rw [← comb_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hn, hq2]; rfl

/-- Satisfiability: a concrete corner (edges e0, e1, e2 of the cube corner): hypotheses hold and the
conclusion `h1 |y_0| <= |w|` is instantiated. -/
example : D3ob (!₂[(1:ℝ),0,0]) (!₂[0,1,0]) (!₂[0,0,1]) ≠ 0 := by simp [D3ob]


/-- edge coordinates (Cramer) of `w` in the edge basis -/
noncomputable def coordK (u0 u1 u2 w : ℝ³) : Fin 3 → ℝ :=
  ![D3ob w u1 u2 / D3ob u0 u1 u2, D3ob u0 w u2 / D3ob u0 u1 u2, D3ob u0 u1 w / D3ob u0 u1 u2]

theorem coord_bound (u0 u1 u2 : ℝ³) (hD : D3ob u0 u1 u2 ≠ 0)
    (hp : inner ℝ u0 u1 ≤ 0) (hq : inner ℝ u0 u2 ≤ 0) (hr : inner ℝ u1 u2 ≤ 0) (w : ℝ³) (k : Fin 3) :
    hApex u0 u1 u2 * |coordK u0 u1 u2 w k| ≤ ‖w‖ := by
  obtain ⟨y0, y1, y2, -, b0, b1, b2⟩ := euclid_HA_coord u0 u1 u2 hD hp hq hr w
  have hw := cramerOB1 u0 u1 u2 hD w
  have hO := ob1_of_edges u0 u1 u2 hD hp hq hr
  have hn : ‖w‖ = Real.sqrt (qf (inner ℝ u0 u0) (inner ℝ u1 u1) (inner ℝ u2 u2) (inner ℝ u0 u1)
      (inner ℝ u0 u2) (inner ℝ u1 u2) (D3ob w u1 u2 / D3ob u0 u1 u2) (D3ob u0 w u2 / D3ob u0 u1 u2)
      (D3ob u0 u1 w / D3ob u0 u1 u2)) := by
    rw [← comb_sq, ← hw, Real.sqrt_sq (norm_nonneg _)]
  have := h1_mul_abs_le hO (D3ob w u1 u2 / D3ob u0 u1 u2) (D3ob u0 w u2 / D3ob u0 u1 u2)
    (D3ob u0 u1 w / D3ob u0 u1 u2)
  rw [hn]
  fin_cases k
  · exact this.1
  · exact this.2.1
  · exact this.2.2

/-- Euclidean HA with explicit weights. -/
theorem euclid_HA_comb (o e0 e1 e2 : ℝ³) (hD : D3ob (e0 - o) (e1 - o) (e2 - o) ≠ 0)
    (hp : inner ℝ (e0 - o) (e1 - o) ≤ 0) (hq : inner ℝ (e0 - o) (e2 - o) ≤ 0)
    (hr : inner ℝ (e1 - o) (e2 - o) ≤ 0) :
    ∃ f0 f1 f2 : ℝ, 0 ≤ f0 ∧ 0 ≤ f1 ∧ 0 ≤ f2 ∧ f0 + f1 + f2 = 1 ∧
      ‖o - (f0 • e0 + f1 • e1 + f2 • e2)‖ ≤ hApex (e0 - o) (e1 - o) (e2 - o) := by
  have hO := ob1_of_edges _ _ _ hD hp hq hr
  obtain ⟨f0, f1, f2, n0, n1, n2, hs, hq2⟩ := HA_B hO
  refine ⟨f0, f1, f2, n0, n1, n2, hs, ?_⟩
  have e : o - (f0 • e0 + f1 • e1 + f2 • e2) = -(f0 • (e0 - o) + f1 • (e1 - o) + f2 • (e2 - o)) := by
    have : o = (f0 + f1 + f2) • o := by rw [hs, one_smul]
    rw [smul_sub, smul_sub, smul_sub]
    conv_lhs => rw [this]
    simp only [add_smul]; abel
  rw [e, norm_neg]
  have hn : ‖f0 • (e0 - o) + f1 • (e1 - o) + f2 • (e2 - o)‖ = Real.sqrt (qf (inner ℝ (e0 - o) (e0 - o))
      (inner ℝ (e1 - o) (e1 - o)) (inner ℝ (e2 - o) (e2 - o)) (inner ℝ (e0 - o) (e1 - o))
      (inner ℝ (e0 - o) (e2 - o)) (inner ℝ (e1 - o) (e2 - o)) f0 f1 f2) := by
    rw [← comb_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hn, hq2]; rfl

/-- Binet-Cauchy / width lemma: for `n` a unit vector orthogonal to `a`, `|a| |<n,b>| <= |a x b|`. -/
theorem width_le_cross (a n b : ℝ³) (hn : ‖n‖ = 1) (han : inner ℝ a n = 0) :
    ‖a‖ * |inner ℝ n b| ≤ ‖MinimalityExtra.cross a b‖ := by
  have hc : ∀ u v : ℝ³, inner ℝ (MinimalityExtra.cross a u) (MinimalityExtra.cross a v)
      = inner ℝ a a * inner ℝ u v - inner ℝ a v * inner ℝ u a := by
    intro u v
    simp only [inner3c, MinimalityExtra.cross]
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h1 : inner ℝ (MinimalityExtra.cross a b) (MinimalityExtra.cross a n) = ‖a‖^2 * inner ℝ b n := by
    rw [hc, real_inner_self_eq_norm_sq, han]; ring
  have h2 : ‖MinimalityExtra.cross a n‖ = ‖a‖ := by
    have := hc n n
    simp only [real_inner_self_eq_norm_sq, hn, han] at this
    have h3 : ‖MinimalityExtra.cross a n‖ ^ 2 = ‖a‖ ^ 2 := by rw [this]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  have h4 := abs_real_inner_le_norm (MinimalityExtra.cross a b) (MinimalityExtra.cross a n)
  rw [h1, h2, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖a‖^2), real_inner_comm] at h4
  rcases eq_or_lt_of_le (norm_nonneg a) with h0 | hpos
  · rw [← h0]; simp
  · nlinarith [mul_pos hpos hpos]

/-- A unit vector orthogonal to `a ≠ 0`. -/
theorem exists_unit_perp (a : ℝ³) (ha : a ≠ 0) : ∃ n : ℝ³, ‖n‖ = 1 ∧ inner ℝ a n = 0 := by
  have key : ∀ e : ℝ³, MinimalityExtra.cross a e ≠ 0 → ∃ n : ℝ³, ‖n‖ = 1 ∧ inner ℝ a n = 0 := by
    intro e he
    refine ⟨(‖MinimalityExtra.cross a e‖⁻¹) • MinimalityExtra.cross a e, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 he)
    · rw [inner_smul_right]
      have : inner ℝ a (MinimalityExtra.cross a e) = 0 := by
        simp [MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [this]; simp
  by_contra hcon
  push Not at hcon
  have c0 : MinimalityExtra.cross a (EuclideanSpace.single 0 1) = 0 := by
    by_contra h; exact absurd (key _ h) (by push Not; exact hcon)
  have c1 : MinimalityExtra.cross a (EuclideanSpace.single 1 1) = 0 := by
    by_contra h; exact absurd (key _ h) (by push Not; exact hcon)
  have c2 : MinimalityExtra.cross a (EuclideanSpace.single 2 1) = 0 := by
    by_contra h; exact absurd (key _ h) (by push Not; exact hcon)
  apply ha
  ext i
  have e0 := congrArg (fun v : ℝ³ => v 0) c0
  have e1 := congrArg (fun v : ℝ³ => v 1) c0
  have e2 := congrArg (fun v : ℝ³ => v 2) c1
  have e3 := congrArg (fun v : ℝ³ => v 0) c1
  have e4 := congrArg (fun v : ℝ³ => v 0) c2
  have e5 := congrArg (fun v : ℝ³ => v 1) c2
  simp [MinimalityExtra.cross] at e0 e1 e2 e3 e4 e5
  fin_cases i <;> simp <;> linarith


theorem cross_smul_smul (s : ℝ) (a b : ℝ³) :
    MinimalityExtra.cross (s • a) (s • b) = (s * s) • MinimalityExtra.cross a b := by
  ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring

theorem transfer (D : ℝ) (hD : D ≠ 0) (P : ℝ³) (V : Finset ℝ³)
    (h : IsRupert (V.image fun z => D⁻¹ • (z - P))) : IsRupert V := by
  classical
  have h1 := Noperts.Pipeline.isRupert_image_smul D hD _ h
  have h2 := Noperts.Pipeline.isRupert_image_add P _ h1
  convert h2 using 1
  simp only [Finset.image_image]
  symm
  convert Finset.image_id using 1
  refine Finset.image_congr fun z _ => ?_
  simp [smul_smul, hD]

theorem comb_mem (S : Finset ℝ³) {e0 e1 e2 : ℝ³} (h0 : e0 ∈ S) (h1 : e1 ∈ S) (h2 : e2 ∈ S)
    {f0 f1 f2 : ℝ} (n0 : 0 ≤ f0) (n1 : 0 ≤ f1) (n2 : 0 ≤ f2) (hs : f0 + f1 + f2 = 1) :
    f0 • e0 + f1 • e1 + f2 • e2 ∈ convexHull ℝ (S : Set ℝ³) := by
  have hc := convex_convexHull ℝ (S : Set ℝ³)
  have m0 := subset_convexHull ℝ (S : Set ℝ³) (Finset.mem_coe.2 h0)
  have m1 := subset_convexHull ℝ (S : Set ℝ³) (Finset.mem_coe.2 h1)
  have m2 := subset_convexHull ℝ (S : Set ℝ³) (Finset.mem_coe.2 h2)
  have := hc.sum_mem (t := Finset.univ) (w := ![f0, f1, f2]) (z := ![e0, e1, e2])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- **CapK** (non-explicit): there is a bound `T0` such that every solid 7-point set whose vertex `1` has
pairwise non-acute, independent edges to `x 0, x 2, x 6` (the OB1 corner) and some vertex with an
edge-coordinate of absolute value at least `T0` is Rupert. -/
def CapK : Prop :=
  ∃ T0 : ℝ, ∀ x : Fin 7 → ℝ³,
    LinearIndependent ℝ ![x 0 - x 1, x 2 - x 1, x 6 - x 1] →
    inner ℝ (x 0 - x 1) (x 2 - x 1) ≤ 0 → inner ℝ (x 0 - x 1) (x 6 - x 1) ≤ 0 →
    inner ℝ (x 2 - x 1) (x 6 - x 1) ≤ 0 →
    (interior (convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty →
    (∃ v : Fin 7, ∃ k : Fin 3,
      T0 ≤ |coordK (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x v - x 1) k|) →
    IsRupert (Finset.univ.image x)

theorem capK : CapK := by
  classical
  have hα0 : 0 < Minimality.thinAlpha 7 := Minimality.thinAlpha_pos 7
  generalize hαdef : Minimality.thinAlpha 7 = α at hα0
  obtain ⟨ε, hε, hNear⟩ := RupertStab.rupertNearFewPoints (α / 8) (by positivity)
  refine ⟨1 + 16 / α + 1 / ε, ?_⟩
  intro x hli hp hq hr hsol ⟨v, k, hv⟩
  have hD := D3ob_ne _ _ _ hli
  obtain ⟨r, hrdef⟩ : ∃ r, r = α / 8 := ⟨_, rfl⟩
  rw [← hrdef] at hNear
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have mW : ∀ i : Fin 7, i ≠ 1 → x i ∈ (Finset.univ.erase (1:Fin 7)).image x :=
    fun i hi => Finset.mem_image_of_mem x (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  obtain ⟨W, hWdef⟩ : ∃ W : Finset ℝ³, W = (Finset.univ.erase (1:Fin 7)).image x := ⟨_, rfl⟩
  have mW' : ∀ i : Fin 7, i ≠ 1 → x i ∈ W := fun i hi => hWdef ▸ mW i hi
  have hWne : W.Nonempty := ⟨x 0, mW' 0 (by decide)⟩
  obtain ⟨⟨P, Q⟩, hPQ, hmax⟩ := (W ×ˢ W).exists_max_image (fun pq => ‖pq.1 - pq.2‖)
    (hWne.product hWne)
  obtain ⟨hPW, hQW⟩ := Finset.mem_product.1 hPQ
  have hdiam : ∀ a ∈ W, ∀ b ∈ W, ‖a - b‖ ≤ ‖P - Q‖ :=
    fun a ha b hb => hmax (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
  obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = ‖P - Q‖ := ⟨_, rfl⟩
  rw [← hDd] at hdiam
  have hDpos : 0 < Dd := by
    have h02 : x 0 - x 2 ≠ 0 := by
      intro h
      have h' : x 0 = x 2 := sub_eq_zero.1 h
      apply hD; unfold D3ob; rw [h']; ring
    exact lt_of_lt_of_le (norm_pos_iff.2 h02) (hdiam _ (mW' 0 (by decide)) _ (mW' 2 (by decide)))
  obtain ⟨f0, f1, f2, n0, n1, n2, hs, hf⟩ := euclid_HA_comb (x 1) (x 0) (x 2) (x 6) hD hp hq hr
  obtain ⟨h, hh⟩ : ∃ h, h = hApex (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := ⟨_, rfl⟩
  rw [← hh] at hf
  have hh0 : 0 ≤ h := by rw [hh]; exact Real.sqrt_nonneg _
  obtain ⟨f, hfdef⟩ : ∃ f, f = f0 • x 0 + f1 • x 2 + f2 • x 6 := ⟨_, rfl⟩
  rw [← hfdef] at hf
  have hball : ∀ i, i ≠ 1 → ‖x i - f‖ ≤ Dd := by
    intro i hi
    have hW : ∀ j, j ≠ 1 → ‖x i - x j‖ ≤ Dd := fun j hj => hdiam _ (mW' i hi) _ (mW' j hj)
    have e : x i - f = f0 • (x i - x 0) + f1 • (x i - x 2) + f2 • (x i - x 6) := by
      have : x i = (f0 + f1 + f2) • x i := by rw [hs, one_smul]
      conv_lhs => rw [this]
      rw [hfdef]; simp only [smul_sub, add_smul]; abel
    rw [e]
    calc _ ≤ ‖f0 • (x i - x 0)‖ + ‖f1 • (x i - x 2)‖ + ‖f2 • (x i - x 6)‖ := norm_add₃_le
      _ = f0 * ‖x i - x 0‖ + f1 * ‖x i - x 2‖ + f2 * ‖x i - x 6‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg n0, abs_of_nonneg n1, abs_of_nonneg n2]
      _ ≤ f0 * Dd + f1 * Dd + f2 * Dd := by
          gcongr
          · exact hW 0 (by decide)
          · exact hW 2 (by decide)
          · exact hW 6 (by decide)
      _ = Dd := by rw [← add_mul, ← add_mul, hs, one_mul]
  have hvb : ‖x v - x 1‖ ≤ Dd + h := by
    by_cases hv1 : v = 1
    · subst hv1; simp; linarith
    · calc ‖x v - x 1‖ = ‖(x v - f) + (f - x 1)‖ := by congr 1; abel
        _ ≤ ‖x v - f‖ + ‖f - x 1‖ := norm_add_le _ _
        _ ≤ Dd + h := by rw [norm_sub_rev f]; exact add_le_add (hball v hv1) hf
  have hcb := coord_bound _ _ _ hD hp hq hr (x v - x 1) k
  rw [← hh] at hcb
  have hT : h * (1 + 16 / α + 1 / ε) ≤ Dd + h :=
    (mul_le_mul_of_nonneg_left hv hh0).trans (hcb.trans hvb)
  have t1 : 0 ≤ h * (1 / ε) := by positivity
  have t2 : 0 ≤ h * (16 / α) := by positivity
  have e : h * (1 + 16 / α + 1 / ε) = h + h * (16 / α) + h * (1 / ε) := by ring
  have hA1 : h * (16 / α) ≤ Dd := by linarith
  have hA2 : h * (1 / ε) ≤ Dd := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hα0] at hA1
  rw [mul_one_div, div_le_iff₀ hε] at hA2
  by_cases hA : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, r * Dd ^ 2 ≤ ‖MinimalityExtra.cross (b - a) (c - a)‖
  · -- fat case: normalise and use rupertNearFewPoints
    obtain ⟨g, hg⟩ : ∃ g : ℝ³ → ℝ³, g = fun z => Dd⁻¹ • (z - P) := ⟨_, rfl⟩
    have hgsub : ∀ a b, g a - g b = Dd⁻¹ • (a - b) := by
      intro a b; rw [hg]; simp only; module
    refine transfer Dd hDpos.ne' P _ ?_
    rw [← hg]
    refine hNear _ (W.image g) ?_ ?_ ?_ ?_ ?_
    · refine Finset.card_image_le.trans ?_
      rw [hWdef]
      exact Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      rw [hg]; simp only
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hDpos.le, inv_mul_le_iff₀ hDpos]
      simpa using hdiam z hz P hPW
    · obtain ⟨a, ha, b, hb, c, hc, hab⟩ := hA
      refine ⟨g a, Finset.mem_image_of_mem g ha, g b, Finset.mem_image_of_mem g hb, g c,
        Finset.mem_image_of_mem g hc, ?_⟩
      rw [hgsub, hgsub, cross_smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ Dd⁻¹ * Dd⁻¹)]
      calc r = (Dd⁻¹ * Dd⁻¹) * (r * Dd ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      by_cases hi : i = 1
      · subst hi
        refine ⟨g f, ?_, ?_⟩
        · have e2 : g f = f0 • g (x 0) + f1 • g (x 2) + f2 • g (x 6) := by
            have hf2 : f2 = 1 - f0 - f1 := by linarith
            rw [hfdef, hg]; simp only; subst hf2; module
          rw [e2]
          exact comb_mem _ (Finset.mem_image_of_mem g (mW' 0 (by decide)))
            (Finset.mem_image_of_mem g (mW' 2 (by decide)))
            (Finset.mem_image_of_mem g (mW' 6 (by decide))) n0 n1 n2 hs
        · rw [dist_eq_norm, hgsub, norm_smul, norm_inv, Real.norm_of_nonneg hDpos.le, inv_mul_le_iff₀ hDpos]
          calc ‖x 1 - f‖ ≤ h := hf
            _ ≤ Dd * ε := hA2
      · exact ⟨g (x i), subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem g (mW' i hi))),
          by rw [dist_self]; exact hε.le⟩
    · intro w hw
      refine ⟨w, subset_convexHull ℝ _ (Finset.mem_coe.2 ?_), by rw [dist_self]; exact hε.le⟩
      refine Finset.image_subset_image ?_ hw
      intro z hz
      rw [hWdef] at hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image_of_mem x (Finset.mem_univ _)
  · -- thin case
    push Not at hA
    have hQP : ‖Q - P‖ = Dd := by rw [hDd, norm_sub_rev]
    obtain ⟨n, hn1, hn2⟩ := exists_unit_perp (Q - P) (by
      intro h0; rw [h0, norm_zero] at hQP; linarith)
    have hsW : ∀ z ∈ W, |inner ℝ n (z - P)| ≤ r * Dd := by
      intro z hz
      have h1 := width_le_cross (Q - P) n (z - P) hn1 hn2
      have h2 := hA P hPW Q hQW z hz
      rw [hQP] at h1
      have : Dd * |inner ℝ n (z - P)| ≤ Dd * (r * Dd) := by nlinarith
      exact le_of_mul_le_mul_left this hDpos
    have hsf : |inner ℝ n (f - P)| ≤ r * Dd := by
      have e : f - P = f0 • (x 0 - P) + f1 • (x 2 - P) + f2 • (x 6 - P) := by
        have : P = (f0 + f1 + f2) • P := by rw [hs, one_smul]
        conv_lhs => rw [this]
        rw [hfdef]; simp only [smul_sub, add_smul]; abel
      rw [e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have b0 := abs_le.1 (hsW _ (mW' 0 (by decide)))
      have b1 := abs_le.1 (hsW _ (mW' 2 (by decide)))
      have b2 := abs_le.1 (hsW _ (mW' 6 (by decide)))
      have hrs : f0 * (r * Dd) + f1 * (r * Dd) + f2 * (r * Dd) = r * Dd := by
        rw [← add_mul, ← add_mul, hs, one_mul]
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg n0 (sub_nonneg.2 b0.1), mul_nonneg n0 (sub_nonneg.2 b0.2),
        mul_nonneg n1 (sub_nonneg.2 b1.1), mul_nonneg n1 (sub_nonneg.2 b1.2),
        mul_nonneg n2 (sub_nonneg.2 b2.1), mul_nonneg n2 (sub_nonneg.2 b2.2)]
    have hsall : ∀ i, |inner ℝ n (x i - P)| ≤ r * Dd + h := by
      intro i
      by_cases hi : i = 1
      · subst hi
        have e : inner ℝ n (x 1 - P) = inner ℝ n (x 1 - f) + inner ℝ n (f - P) := by
          rw [← inner_add_right]; congr 1; abel
        rw [e]
        have h3 : |inner ℝ n (x 1 - f)| ≤ h := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [hn1, one_mul]; exact hf
        calc _ ≤ |inner ℝ n (x 1 - f)| + |inner ℝ n (f - P)| := abs_add_le _ _
          _ ≤ h + r * Dd := add_le_add h3 hsf
          _ = _ := by ring
      · exact (hsW _ (mW' i hi)).trans (by linarith)
    have hpair : ∀ i j, |inner ℝ n (x i - x j)| ≤ 2 * (r * Dd + h) := by
      intro i j
      have e : inner ℝ n (x i - x j) = inner ℝ n (x i - P) - inner ℝ n (x j - P) := by
        rw [← inner_sub_right]; congr 1; abel
      rw [e]
      calc _ ≤ |inner ℝ n (x i - P)| + |inner ℝ n (x j - P)| := abs_sub _ _
        _ ≤ _ := by linarith [hsall i, hsall j]
    obtain ⟨i0, -, hi0⟩ := Finset.mem_image.1 (hWdef ▸ hPW : P ∈ (Finset.univ.erase (1:Fin 7)).image x)
    obtain ⟨j0, -, hj0⟩ := Finset.mem_image.1 (hWdef ▸ hQW : Q ∈ (Finset.univ.erase (1:Fin 7)).image x)
    have hthin : 2 * (r * Dd + h) < Minimality.thinAlpha 7 * ‖x i0 - x j0‖ := by
      rw [hi0, hj0, ← hDd, hαdef]
      have : r * Dd = α / 8 * Dd := by rw [hrdef]
      nlinarith [mul_pos hα0 hDpos]
    exact Minimality.isRupert_of_boxApplies _ hsol
      (Minimality.boxApplies_of_thin_fin x hsol n (by rw [real_inner_self_eq_norm_sq, hn1]; norm_num)
        _ hpair i0 j0 hthin)


/-- Satisfiability of the corner hypotheses of `CapK` (cube corner at the origin). -/
example : LinearIndependent ℝ ![(!₂[(1:ℝ),0,0] : ℝ³) - 0, !₂[0,1,0] - 0, !₂[0,0,1] - 0] ∧
    inner ℝ ((!₂[(1:ℝ),0,0] : ℝ³) - 0) (!₂[0,1,0] - 0) ≤ 0 := by
  refine ⟨?_, by simp [PiLp.inner_apply, Fin.sum_univ_three]⟩
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CapKOB1
