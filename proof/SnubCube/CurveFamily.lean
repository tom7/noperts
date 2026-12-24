module

public import SnubCube.CurveNopert

@[expose] public section

/-!
# The solids of the curve are pairwise not similar

The least distance of two vertices of `V w` is `σ √(2 (x² + 1))` and the largest is
`σ √(2 (x² + 1) + 4 (w² + x))`, with `x = (w + 1)/(w - 1)`.  Their ratio changes strictly with `w`.
For the 24 · 24 differences `g p - h p` the square of the length is one of 17 quadratic forms in
`p = (x, 1, -w)`; the inequalities between them follow from `x w = x + w + 1` and `w² ≥ 2 x + 2 w + 1`,
which is an equality at the snub cube (there three kinds of edges have the same length).
-/

namespace SnubCube.Curve

open Noperts Noperts.Pipeline Filter
open scoped Topology

/-- The vertices of the solid at `w`. -/
noncomputable def V {w : ℝ} (h : Near w) : Finset ℝ³ := (model h).toC4.verts

def en (i : Fin 24) (r c : Fin 3) : ℤ := octaEntry (slotElemData.getD i.val 0) (3 * r.val + c.val)

/-- The entries of `(g - h)ᵀ (g - h)`. -/
def co (i j : Fin 24) (a b : Fin 3) : ℤ :=
  (en i 0 a - en j 0 a) * (en i 0 b - en j 0 b) + (en i 1 a - en j 1 a) * (en i 1 b - en j 1 b) +
    (en i 2 a - en j 2 a) * (en i 2 b - en j 2 b)

def cf (i j : Fin 24) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (co i j 0 0, co i j 1 1, co i j 2 2, co i j 0 1, co i j 1 2, co i j 0 2)

/-- The quadratic form at `(x, 1, -w)`. -/
def qf (x w : ℝ) (c : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℝ :=
  c.1 * x ^ 2 + c.2.1 + c.2.2.1 * w ^ 2 + 2 * (c.2.2.2.1 * x - c.2.2.2.2.1 * w - c.2.2.2.2.2 * (x * w))

/-- The forms of the differences of two distinct vertices. -/
def forms : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(2, 2, 0, 0, 0, 0), (2, 2, 2, -1, 1, 1), (2, 4, 2, 0, 0, 2), (4, 4, 0, 0, 0, 0), (4, 2, 2, 0, 2, 0),
    (0, 2, 2, 0, 0, 0), (2, 2, 2, 1, -1, 1), (2, 0, 2, 0, 0, 0), (2, 2, 2, 1, 1, -1), (2, 2, 2, -1, -1, -1),
    (2, 2, 4, -2, 0, 0), (0, 4, 4, 0, 0, 0), (4, 2, 2, 0, -2, 0), (2, 4, 2, 0, 0, -2), (4, 0, 4, 0, 0, 0),
    (2, 2, 4, 2, 0, 0)]

theorem cf_mem : ∀ i j : Fin 24, i = j ∨ cf i j ∈ forms := by decide +kernel
theorem cf_min : cf 0 6 = (2, 2, 0, 0, 0, 0) := by decide +kernel
theorem cf_max : cf 0 23 = (2, 2, 4, 2, 0, 0) := by decide +kernel

/-- The first coordinate of the seed. -/
noncomputable def xx (w : ℝ) : ℝ := (w + 1) / (w - 1)

theorem vertex_apply {w : ℝ} (h : Near w) (i : Fin 24) (r : Fin 3) :
    (model h).toC4.vertex i r = snubScale * (en i r 0 * xx w + en i r 1 - en i r 2 * w) := by
  rw [OModel.toC4_vertex, OModel.orbit]
  change ((octaMatrix ⟨slotElemData.getD i.val 0, _⟩).toEuclideanLin (base w)) r = _
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, octaMatrix, Matrix.of_apply,
    base, Matrix.cons_val, en, xx]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

theorem dist_sq {w : ℝ} (h : Near w) (i j : Fin 24) :
    dist ((model h).toC4.vertex i) ((model h).toC4.vertex j) ^ 2 = (snubScale : ℝ) ^ 2 * qf (xx w) w (cf i j) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, vertex_apply, qf, cf, co]
  push_cast
  ring

theorem bounds {w : ℝ} (h : Near w) : 1.839 ≤ xx w ∧ xx w ≤ 1.84 ∧ 3.382 ≤ w ∧ w ≤ 3.383 ∧
    xx w * w = xx w + w + 1 ∧ 2 * xx w + 2 * w + 1 ≤ w ^ 2 := by
  obtain ⟨b1, b2⟩ := s0_bounds
  have h1 := h.1
  have h2 := h.2
  have hd : 0 < w - 1 := by linarith
  have e : xx w * (w - 1) = w + 1 := div_mul_cancel₀ _ hd.ne'
  have hm := h.onCurve.good.2.2
  refine ⟨?_, ?_, by linarith, by linarith, by linarith, ?_⟩
  · unfold xx; rw [le_div_iff₀ hd]; linarith
  · unfold xx; rw [div_le_iff₀ hd]; linarith
  · have : 0 ≤ (w ^ 2 - (2 * xx w + 2 * w + 1)) * (w - 1) := by
      have : (w ^ 2 - (2 * xx w + 2 * w + 1)) * (w - 1) = KCap.Curve.WQ.mR w := by
        unfold KCap.Curve.WQ.mR; linear_combination -2 * e
      rw [this]; exact hm
    linarith [(mul_nonneg_iff_of_pos_right hd).mp this]

theorem forms_bound {w : ℝ} (h : Near w) : ∀ c ∈ forms,
    2 * (xx w ^ 2 + 1) ≤ qf (xx w) w c ∧ qf (xx w) w c ≤ 2 * (xx w ^ 2 + 1) + 4 * (w ^ 2 + xx w) := by
  obtain ⟨x1, x2, w1, w2, e, hm⟩ := bounds h
  have a1 : 3.38 ≤ xx w ^ 2 := by nlinarith
  have a2 : xx w ^ 2 ≤ 3.39 := by nlinarith
  have a3 : 11.43 ≤ w ^ 2 := by nlinarith
  have a4 : w ^ 2 ≤ 11.45 := by nlinarith
  simp only [forms, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, qf, e]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith

/-- Two finite sets are similar: a map that multiplies all distances by one positive number takes one onto the
other. -/
def Similar (A B : Finset ℝ³) : Prop :=
  ∃ (f : ℝ³ → ℝ³) (s : ℝ), 0 < s ∧ (∀ x y, dist (f x) (f y) = s * dist x y) ∧ A.image f = B

/-- The square of the least distance and of the largest distance, without the scale. -/
noncomputable def lo2 (w : ℝ) : ℝ := 2 * (xx w ^ 2 + 1)
noncomputable def hi2 (w : ℝ) : ℝ := 2 * (xx w ^ 2 + 1) + 4 * (w ^ 2 + xx w)

theorem mem_V {w : ℝ} (h : Near w) {v : ℝ³} : v ∈ V h ↔ ∃ i, (model h).toC4.vertex i = v := by
  simp [V, CyclicModel.verts]

theorem dist_V {w : ℝ} (h : Near w) {a b : ℝ³} (ha : a ∈ V h) (hb : b ∈ V h) (hab : a ≠ b) :
    (snubScale : ℝ) ^ 2 * lo2 w ≤ dist a b ^ 2 ∧ dist a b ^ 2 ≤ (snubScale : ℝ) ^ 2 * hi2 w := by
  obtain ⟨i, rfl⟩ := (mem_V h).mp ha
  obtain ⟨j, rfl⟩ := (mem_V h).mp hb
  rcases cf_mem i j with rfl | hc
  · exact absurd rfl hab
  · have hs : (0 : ℝ) ≤ (snubScale : ℝ) ^ 2 := by positivity
    rw [dist_sq]
    exact ⟨mul_le_mul_of_nonneg_left (forms_bound h _ hc).1 hs, mul_le_mul_of_nonneg_left (forms_bound h _ hc).2 hs⟩

theorem lo2_pos (w : ℝ) : 0 < lo2 w := by unfold lo2; positivity

theorem attained {w : ℝ} (h : Near w) : (∃ a ∈ V h, ∃ b ∈ V h, a ≠ b ∧ dist a b ^ 2 = (snubScale : ℝ) ^ 2 * lo2 w) ∧
    ∃ a ∈ V h, ∃ b ∈ V h, a ≠ b ∧ dist a b ^ 2 = (snubScale : ℝ) ^ 2 * hi2 w := by
  have hs : (0 : ℝ) < (snubScale : ℝ) ^ 2 := pow_pos snubScale_pos 2
  have hx := (bounds h).1
  have hh : 0 < hi2 w := by unfold hi2; positivity
  have ne : ∀ {a b : ℝ³} {q : ℝ}, 0 < q → dist a b ^ 2 = (snubScale : ℝ) ^ 2 * q → a ≠ b := by
    rintro a b q hq h1 rfl
    rw [dist_self, zero_pow two_ne_zero] at h1
    exact (mul_pos hs hq).ne h1
  have h1 := dist_sq h 0 6
  have h2 := dist_sq h 0 23
  rw [cf_min] at h1
  rw [cf_max] at h2
  have h1' : dist ((model h).toC4.vertex 0) ((model h).toC4.vertex 6) ^ 2 = (snubScale : ℝ) ^ 2 * lo2 w := by
    rw [h1]; simp only [qf, lo2]; push_cast; ring
  have h2' : dist ((model h).toC4.vertex 0) ((model h).toC4.vertex 23) ^ 2 = (snubScale : ℝ) ^ 2 * hi2 w := by
    rw [h2]; simp only [qf, hi2]; push_cast; ring
  exact ⟨⟨_, (mem_V h).mpr ⟨_, rfl⟩, _, (mem_V h).mpr ⟨_, rfl⟩, ne (lo2_pos w) h1', h1'⟩,
    ⟨_, (mem_V h).mpr ⟨_, rfl⟩, _, (mem_V h).mpr ⟨_, rfl⟩, ne hh h2', h2'⟩⟩

/-- Similar solids have the same ratio of the largest to the least distance. -/
theorem ratio_eq {w w' : ℝ} (h : Near w) (h' : Near w') (hS : Similar (V h) (V h')) :
    lo2 w * hi2 w' = lo2 w' * hi2 w := by
  obtain ⟨f, s, hs, hf, himg⟩ := hS
  have hσ : (0 : ℝ) < (snubScale : ℝ) ^ 2 := pow_pos snubScale_pos 2
  have hs2 : 0 < s ^ 2 := by positivity
  have hfm : ∀ {a}, a ∈ V h → f a ∈ V h' := fun ha => himg ▸ Finset.mem_image_of_mem f ha
  have hinj : ∀ {a b}, a ≠ b → f a ≠ f b := fun {a b} hab e => by
    have := hf a b
    rw [e, dist_self] at this
    exact hab (dist_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hs.ne'))
  have hd : ∀ a b, dist (f a) (f b) ^ 2 = s ^ 2 * dist a b ^ 2 := fun a b => by rw [hf, mul_pow]
  have pre : ∀ {a b}, a ∈ V h' → b ∈ V h' → a ≠ b → ∃ c ∈ V h, ∃ d ∈ V h, c ≠ d ∧ dist a b ^ 2 = s ^ 2 * dist c d ^ 2 := by
    intro a b ha hb hab
    rw [← himg] at ha hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hb
    exact ⟨c, hc, d, hd', fun e => hab (e ▸ rfl), hd c d⟩
  obtain ⟨⟨a, ha, b, hb, hab, e1⟩, ⟨c, hc, d, hd', hcd, e2⟩⟩ := attained h
  obtain ⟨⟨a', ha', b', hb', hab', e1'⟩, ⟨c', hc', d', hd'', hcd', e2'⟩⟩ := attained h'
  have l1 := (dist_V h' (hfm ha) (hfm hb) (hinj hab)).1
  have u1 := (dist_V h' (hfm hc) (hfm hd') (hinj hcd)).2
  rw [hd, e1] at l1
  rw [hd, e2] at u1
  obtain ⟨p, hp, q, hq, hpq, e3⟩ := pre ha' hb' hab'
  obtain ⟨p', hp', q', hq', hpq', e4⟩ := pre hc' hd'' hcd'
  have l2 := mul_le_mul_of_nonneg_left (dist_V h hp hq hpq).1 hs2.le
  have u2 := mul_le_mul_of_nonneg_left (dist_V h hp' hq' hpq').2 hs2.le
  rw [← e3, e1'] at l2
  rw [← e4, e2'] at u2
  have x1 : lo2 w' = s ^ 2 * lo2 w := by
    apply mul_left_cancel₀ hσ.ne'; linarith
  have x2 : hi2 w' = s ^ 2 * hi2 w := by
    apply mul_left_cancel₀ hσ.ne'; linarith
  rw [x1, x2]; ring

theorem ratio_lt {w w' : ℝ} (h : Near w) (h' : Near w') (hlt : w < w') : lo2 w' * hi2 w < lo2 w * hi2 w' := by
  obtain ⟨x1, x2, w1, w2, e, -⟩ := bounds h
  obtain ⟨y1, y2, v1, v2, e', -⟩ := bounds h'
  have hd : (xx w - xx w') * ((w - 1) * (w' - 1)) = 2 * (w' - w) := by
    linear_combination (w' - 1) * e - (w - 1) * e'
  have hp : 5 ≤ (w - 1) * (w' - 1) := by nlinarith
  have hx : xx w' < xx w := by
    by_contra hn
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hn)) (by linarith : 0 ≤ (w - 1) * (w' - 1))]
  have hx2 : 5 * (xx w - xx w') ≤ 2 * (w' - w) := by nlinarith
  have g1 : w ^ 2 + xx w < w' ^ 2 + xx w' := by nlinarith
  have g2 : xx w' ^ 2 + 1 < xx w ^ 2 + 1 := by nlinarith
  have g3 : (xx w' ^ 2 + 1) * (w ^ 2 + xx w) < (xx w ^ 2 + 1) * (w' ^ 2 + xx w') :=
    mul_lt_mul'' g2 g1 (by positivity) (by nlinarith)
  unfold lo2 hi2
  nlinarith

/-- **The solids of the curve are pairwise not similar.** -/
theorem not_similar {w w' : ℝ} (h : Near w) (h' : Near w') (hne : w ≠ w') : ¬ Similar (V h) (V h') := by
  intro hS
  have e := ratio_eq h h' hS
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd e (ratio_lt h h' hlt).ne'
  · exact absurd e (ratio_lt h' h hlt).ne

theorem not_coplanar {w : ℝ} (h : Near w) : ¬ Coplanar ℝ (V h : Set ℝ³) := by
  obtain ⟨x1, -, w1, -, -, -⟩ := bounds h
  have m : ∀ i, (model h).toC4.vertex i ∈ (V h : Set ℝ³) := fun i => (mem_V h).mpr ⟨i, rfl⟩
  refine not_coplanar_set_of_det3_ne_zero (m 0) (m 5) (m 12) (m 17) ?_
  have e : ∀ r c, en 0 r c = (![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] : Fin 3 → Fin 3 → ℤ) r c ∧
      en 5 r c = (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℤ) r c ∧
      en 12 r c = (![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]] : Fin 3 → Fin 3 → ℤ) r c ∧
      en 17 r c = (![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℤ) r c := by decide +kernel
  have hs := snubScale_pos
  have hv : det3 ((model h).toC4.vertex 5 - (model h).toC4.vertex 0) ((model h).toC4.vertex 12 - (model h).toC4.vertex 0)
      ((model h).toC4.vertex 17 - (model h).toC4.vertex 0) = 16 * (snubScale : ℝ) ^ 3 * (xx w * w) := by
    simp only [det3, Matrix.det_fin_three, PiLp.sub_apply, vertex_apply, (e _ _).1, (e _ _).2.1, (e _ _).2.2.1,
      (e _ _).2.2.2, Matrix.of_apply, Matrix.cons_val]
    push_cast
    ring1
  have hp : 0 < 16 * (snubScale : ℝ) ^ 3 * (xx w * w) := by positivity
  rw [hv]
  exact hp.ne'

/-- The curve ends at a snub cube. -/
theorem near_s0 : Near s0 := ⟨le_rfl, by norm_num⟩

theorem V_s0 : V near_s0 = snubOModel.toC4.verts := by
  have hb : base s0 = snubV0 := by
    have hd : s0 - 1 ≠ 0 := by have := s0_bounds.1; intro h; linarith
    have : (s0 + 1) / (s0 - 1) = tribonacci := by rw [div_eq_iff hd]; exact trib_eq.symm
    unfold base snubV0
    rw [this]; rfl
  have hv : ∀ i, (model near_s0).toC4.vertex i = snubOModel.toC4.vertex i := fun i => by
    rw [OModel.toC4_vertex, OModel.toC4_vertex, OModel.orbit, OModel.orbit]
    change _ = (octaMatrix (slotOcta i)).toEuclideanLin snubV0
    rw [← hb]; rfl
  ext v
  simp only [V, CyclicModel.verts, Finset.mem_image, Finset.mem_univ, true_and, hv]

/-- The vertices depend continuously on the parameter. -/
theorem tendsto_vertex (i : Fin 24) : Tendsto (fun w : {w // Near w} => (model w.2).toC4.vertex i)
    (𝓝 ⟨s0, near_s0⟩) (𝓝 (snubOModel.toC4.vertex i)) := by
  have hd : s0 - 1 ≠ 0 := by have := s0_bounds.1; intro h; linarith
  have e : snubOModel.toC4.vertex i = (model near_s0).toC4.vertex i := by
    have hb : base s0 = snubV0 := by
      have : (s0 + 1) / (s0 - 1) = tribonacci := by rw [div_eq_iff hd]; exact trib_eq.symm
      unfold base snubV0
      rw [this]; rfl
    rw [OModel.toC4_vertex, OModel.toC4_vertex, OModel.orbit, OModel.orbit]
    change (octaMatrix (slotOcta i)).toEuclideanLin snubV0 = _
    rw [← hb]; rfl
  rw [e, (PiLp.homeomorph 2 _).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro r
  change Tendsto (fun w : {w // Near w} => (model w.2).toC4.vertex i r) _ (𝓝 ((model near_s0).toC4.vertex i r))
  simp only [vertex_apply]
  have hx : ContinuousAt xx s0 := by
    unfold xx; exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) hd
  have : ContinuousAt (fun w : ℝ => (snubScale : ℝ) * (en i r 0 * xx w + en i r 1 - en i r 2 * w)) s0 :=
    continuousAt_const.mul (((continuousAt_const.mul hx).add continuousAt_const).sub (continuousAt_const.mul continuousAt_id))
  exact this.tendsto.comp (continuous_subtype_val.tendsto _)

/-- **A curve of noperts that ends at the snub cube.**  Given the tables of the snub cube and one certificate for
the caps, every solid `V w`, `t² ≤ w ≤ t² + 10⁻¹⁵`, is a nopert, no two of them are similar, and `V t²` is the
snub cube. -/
theorem curve_of_noperts (hS : CertificatesValid) (charts : List (KCap.ChartId × KCap.KTree))
    (hc : (cert charts).check = true) :
    (∀ w (h : Near w), IsNopert (V h)) ∧ (∀ w w' (h : Near w) (h' : Near w'), w ≠ w' → ¬ Similar (V h) (V h')) ∧
      V near_s0 = snubOModel.toC4.verts :=
  ⟨fun _ h => ⟨not_coplanar h, not_isRupert hS charts hc h⟩, fun _ _ h h' => not_similar h h', V_s0⟩

end SnubCube.Curve
