module

public import MinimalityExtra.StoppedWall
public import MinimalityExtra.PairOfOutlines

/-!
# A quadrilateral outline that lies in a plane

Proof of `SolidWithAPlaneQuadrilateralOutlineIsLocallyRupert` and `BipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert`.

- `outline_near`: an outline in a nearby view.
- `level`: the four corners of a plane quadrilateral outline have the same height.
- `solid`: two nearby views contradict each other.
- `exists_z`, `outline`: the view for a bipyramid.
- `exX`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace PlaneQuadrilateralOutline

open Minimality.TricappedViews (on off off')
open EdgeViewOfABipyramid (adjoint_inner)
open StoppedWall (Ring outline_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k : ℝ}

/-- The outline is the same in the views `u + t v` with small `t > 0`. -/
theorem outline_near {u : ℝ³} {r : Fin 4 → Fin 7} (hr : Function.Injective r) (h : HasOutline x u r) (v : ℝ³) : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasOutline x (u + t • v) r := by
  have n1 : ∀ q : Fin 4, q ≠ q + 1 := by decide
  have n2 : ∀ q : Fin 4, q ≠ q + 1 + 1 := by decide
  have edge : ∀ q : Fin 4, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ n : ℝ³, ⟪n, u + t • v⟫ = 0 ∧ ⟪n, x (r (q + 1)) - x (r q)⟫ = 0 ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → ⟪n, x j - x (r q)⟫ < 0 := by
    intro q
    obtain ⟨n, h1, h2, h3⟩ := h.2 q
    obtain ⟨n', h1', -, h3'⟩ := h.2 (q + 1)
    obtain ⟨e, he⟩ : ∃ e, e = x (r (q + 1)) - x (r q) := ⟨_, rfl⟩
    rw [← he] at h2 ⊢
    have ne' : ⟪n', e⟫ ≠ 0 := by
      have := h3' (r q) (fun h => n1 q (hr h)) (fun h => n2 q (hr h))
      rw [← neg_sub, ← he, inner_neg_right] at this
      linarith
    have e0 : e ≠ 0 := fun h => ne' (by rw [h, inner_zero_right])
    have ee : 0 < ⟪e, e⟫ := real_inner_self_pos.2 e0
    -- the part of `u` perpendicular to the edge
    obtain ⟨w, hw⟩ : ∃ w, w = ⟪e, e⟫ • u - ⟪e, u⟫ • e := ⟨_, rfl⟩
    have we : ⟪w, e⟫ = 0 := by rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm e u]; ring
    have w0 : w ≠ 0 := fun h0 => by
      have h4 : ⟪n', w⟫ = 0 := by rw [h0, inner_zero_right]
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1', mul_zero, zero_sub, neg_eq_zero] at h4
      have h5 := (mul_eq_zero.1 h4).resolve_right ne'
      rw [hw, h5, zero_smul, sub_zero] at h0
      exact smul_ne_zero ee.ne' h.1 h0
    have wu : 0 < ⟪w, u⟫ := by
      have h4 : ⟪w, w⟫ = ⟪e, e⟫ * ⟪w, u⟫ := by
        conv_lhs => rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hw, we]
        ring
      exact pos_of_mul_pos_right (h4 ▸ real_inner_self_pos.2 w0) ee.le
    have c1 : ContinuousAt (fun t : ℝ => ⟪w, u⟫ + t * ⟪w, v⟫) 0 := by fun_prop
    have p1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪w, u⟫ + t * ⟪w, v⟫ := (c1.eventually (lt_mem_nhds (by simpa using wu))).filter_mono nhdsWithin_le_nhds
    have p2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, j ≠ r q → j ≠ r (q + 1) → ⟪n, x j - x (r q)⟫ - t * ⟪n, v⟫ / (⟪w, u⟫ + t * ⟪w, v⟫) * ⟪w, x j - x (r q)⟫ < 0 := by
      refine eventually_all.2 fun j => ?_
      by_cases j1 : j = r q
      · exact Eventually.of_forall fun _ h => (h j1).elim
      by_cases j2 : j = r (q + 1)
      · exact Eventually.of_forall fun _ _ h => (h j2).elim
      have c2 : ContinuousAt (fun t : ℝ => ⟪n, x j - x (r q)⟫ - t * ⟪n, v⟫ / (⟪w, u⟫ + t * ⟪w, v⟫) * ⟪w, x j - x (r q)⟫) 0 := by
        refine continuousAt_const.sub ((ContinuousAt.div (by fun_prop) c1 (by simpa using wu.ne')).mul continuousAt_const)
      have := (c2.eventually (gt_mem_nhds (by simpa using h3 j j1 j2))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact this.mono fun t ht _ _ => ht
    filter_upwards [p1, p2] with t t1 t2
    refine ⟨n - (t * ⟪n, v⟫ / (⟪w, u⟫ + t * ⟪w, v⟫)) • w, ?_, ?_, fun j j1 j2 => ?_⟩
    · rw [inner_sub_left, real_inner_smul_left, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, div_mul_cancel₀ _ t1.ne']; ring
    · rw [inner_sub_left, real_inner_smul_left, h2, we]; ring
    · rw [inner_sub_left, real_inner_smul_left]; exact t2 j j1 j2
  have nz : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • v ≠ 0 := by
    have c : ContinuousAt (fun t : ℝ => u + t • v) 0 := by fun_prop
    exact (c.eventually_ne (by simpa using h.1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [nz, eventually_all.2 edge] with t h1 h2
  exact ⟨h1, h2⟩

/-- The signs of the coefficients at two neighboring corners are opposite. -/
theorem alternate {s t p q : ℝ} (hp : p < 0) (hq : q < 0) (h : s * p + t * q = 0) : (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have := mul_neg_of_pos_of_neg hs hp
    exact neg_of_mul_pos_left (by linarith) hq.le
  · have := mul_pos_of_neg_of_neg hs hp
    exact pos_of_mul_neg_left (by linarith) hq.le
  · rw [hs, zero_mul, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right hq.ne

/-- **The diagonals of the outline meet between their ends.** -/
theorem crossing {u : ℝ³} {r : Fin 4 → Fin 7} {l μ : ℝ} (hr : Function.Injective r) (h : HasOutline x u r) (P : l • x (r 1) + (1 - l) • x (r 3) = μ • x (r 0) + (1 - μ) • x (r 2)) :
    0 < l ∧ 0 < 1 - l ∧ 0 < μ ∧ 0 < 1 - μ := by
  have ne : ∀ i j : Fin 4, i ≠ j → r i ≠ r j := fun i j h e => h (hr e)
  obtain ⟨n0, -, e0, s0⟩ := h.2 0
  obtain ⟨n1, -, e1, s1⟩ := h.2 1
  obtain ⟨n2, -, e2, s2⟩ := h.2 2
  have E : ∀ (n y : ℝ³), l * ⟪n, x (r 1) - y⟫ + (1 - l) * ⟪n, x (r 3) - y⟫ = μ * ⟪n, x (r 0) - y⟫ + (1 - μ) * ⟪n, x (r 2) - y⟫ := fun n y => by
    have := congrArg (fun v => ⟪n, v⟫) P
    simp only [inner_add_right, real_inner_smul_right] at this
    simp only [inner_sub_right]
    linear_combination this
  have E0 := E n0 (x (r 0))
  have E1 := E n1 (x (r 1))
  have E2 := E n2 (x (r 2))
  change ⟪n0, x (r 1) - x (r 0)⟫ = 0 at e0
  change ⟪n1, x (r 2) - x (r 1)⟫ = 0 at e1
  change ⟪n2, x (r 3) - x (r 2)⟫ = 0 at e2
  simp only [sub_self, inner_zero_right, e0, e1, e2, mul_zero, zero_add, add_zero] at E0 E1 E2
  have a0 := alternate (s0 (r 2) (ne _ _ (by decide)) (ne _ _ (by decide))) (s0 (r 3) (ne _ _ (by decide)) (ne _ _ (by decide))) (s := 1 - μ) (t := -(1 - l)) (by linarith)
  have a1 := alternate (s1 (r 3) (ne _ _ (by decide)) (ne _ _ (by decide))) (s1 (r 0) (ne _ _ (by decide)) (ne _ _ (by decide))) (s := -(1 - l)) (t := μ) (by linarith)
  have a2 := alternate (s2 (r 0) (ne _ _ (by decide)) (ne _ _ (by decide))) (s2 (r 1) (ne _ _ (by decide)) (ne _ _ (by decide))) (s := μ) (t := -l) (by linarith)
  have μ0 : 0 < 1 - μ := by
    rcases lt_trichotomy (1 - μ) 0 with h | h | h
    · have := a1.1 (a0.2.1 h); linarith
    · have := a1.2.2 (a0.2.2 h); linarith
    · exact h
  have l0 := a0.1 μ0
  have m0 := a1.2.1 l0
  have := a2.1 m0
  exact ⟨by linarith, by linarith, m0, μ0⟩

/-- **All four corners have the same height.** -/
theorem level {u : ℝ³} {r : Fin 4 → Fin 7} {l μ : ℝ} (hx : Function.Injective x) (hr : Function.Injective r) (h : HasOutline x u r)
    (P : l • x (r 1) + (1 - l) • x (r 3) = μ • x (r 0) + (1 - μ) • x (r 2)) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x (r 1) - x (r 3), u⟫ = 0 := by
  obtain ⟨l0, l1, μ0, μ1⟩ := crossing hr h P
  have E := congrArg (fun v => ⟪v, u⟫) P
  simp only [inner_add_left, real_inner_smul_left] at E
  rw [inner_sub_left]
  rcases quadrilateralOutlineAlternates x u r hx hr h hL with Q | Q
  all_goals
    obtain ⟨q1, q2⟩ := max_le_iff.1 Q
    obtain ⟨q11, q12⟩ := le_min_iff.1 q1
    obtain ⟨q21, q22⟩ := le_min_iff.1 q2
    generalize ⟪x (r 0), u⟫ = h0 at *
    generalize ⟪x (r 1), u⟫ = h1 at *
    generalize ⟪x (r 2), u⟫ = h2 at *
    generalize ⟪x (r 3), u⟫ = h3 at *
  · have k1 : h1 ≤ μ * h0 + (1 - μ) * h2 := by linarith [mul_le_mul_of_nonneg_left q11 μ0.le, mul_le_mul_of_nonneg_left q12 μ1.le]
    have k3 : h3 ≤ μ * h0 + (1 - μ) * h2 := by linarith [mul_le_mul_of_nonneg_left q21 μ0.le, mul_le_mul_of_nonneg_left q22 μ1.le]
    have a : 0 ≤ (1 - l) * (h3 - h1) := by linarith
    have b : 0 ≤ l * (h1 - h3) := by linarith
    linarith [nonneg_of_mul_nonneg_right a l1, nonneg_of_mul_nonneg_right b l0]
  · have k1 : μ * h0 + (1 - μ) * h2 ≤ h1 := by linarith [mul_le_mul_of_nonneg_left q11 μ0.le, mul_le_mul_of_nonneg_left q21 μ1.le]
    have k3 : μ * h0 + (1 - μ) * h2 ≤ h3 := by linarith [mul_le_mul_of_nonneg_left q12 μ0.le, mul_le_mul_of_nonneg_left q22 μ1.le]
    have a : 0 ≤ (1 - l) * (h1 - h3) := by linarith
    have b : 0 ≤ l * (h3 - h1) := by linarith
    linarith [nonneg_of_mul_nonneg_right a l1, nonneg_of_mul_nonneg_right b l0]

theorem solid {u : ℝ³} {r : Fin 4 → Fin 7} {l μ : ℝ} (hx : Function.Injective x) (hr : Function.Injective r) (h : HasOutline x u r)
    (P : l • x (r 1) + (1 - l) • x (r 3) = μ • x (r 0) + (1 - μ) • x (r 2)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have h0 := level hx hr h P hL
  obtain ⟨t, h1, t0⟩ := ((outline_near hr h (x (r 1) - x (r 3))).and self_mem_nhdsWithin).exists
  have h2 := level hx hr h1 P hL
  rw [inner_add_right, h0, zero_add, real_inner_smul_right] at h2
  have h3 := inner_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (ne_of_gt t0))
  exact absurd (hr (hx (sub_eq_zero.1 h3))) (by decide)

/-! ### The view of the bipyramid -/

/-- The number `z` of the view `-p + b e - z g`. -/
theorem exists_z {H s : ℝ} (b0 : 0 < b) (k0 : 0 < k) (J0 : 0 < J) (c0 : 0 < c) (Jc : 1 < J + c) (bJ : 1 < b * J + c) (y4 : J * m < b * J + c + k - 1) (s1 : s < 1)
    (e : J * H + c * s + k = 1) : ∃ z, m < z ∧ (1 - b) * k < z * (J + c - 1) ∧ b * s - H < z ∧ z * J < b * J + c + k - 1 := by
  have q0 : 0 < J + c - 1 := by linarith
  have h1 : m < (b * J + c + k - 1) / J := by rw [lt_div_iff₀ J0]; linarith
  have h2 : (1 - b) * k / (J + c - 1) < (b * J + c + k - 1) / J := by
    rw [div_lt_div_iff₀ q0 J0]
    linarith [mul_pos (sub_pos.2 bJ) (add_pos q0 k0)]
  have h3 : b * s - H < (b * J + c + k - 1) / J := by
    rw [lt_div_iff₀ J0]
    linarith [mul_pos (add_pos (mul_pos b0 J0) c0) (sub_pos.2 s1)]
  obtain ⟨z, z1, z2⟩ := exists_between (max_lt (max_lt h1 h2) h3)
  obtain ⟨z3, z5⟩ := max_lt_iff.1 z1
  obtain ⟨z3, z4⟩ := max_lt_iff.1 z3
  exact ⟨z, z3, (div_lt_iff₀ q0).1 z4, z5, (lt_div_iff₀ J0).1 z2⟩

theorem outline (W : Ring x U V a b m i d f J c k) (b1 : b ≤ 1) (bJ : 1 < b * J + c) (y4 : J * m < b * J + c + k - 1) (K : d * (a - 1) ≤ b * (1 - i)) :
    ∃ u, HasOutline x u ![0, 5, 2, 6] := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have d0 := W.d0
  have c0 := W.c0
  have J1 := W.J1
  have i1 : i < 1 := W.iJ.trans J1
  have J0 : 0 < J := i0.trans W.iJ
  have ev := W.ev
  have f0 : 0 < f := by
    have : 0 < b * f := by linarith [mul_pos d0 m0]
    exact pos_of_mul_pos_right this b0.le
  have Jc : 1 < J + c := by linarith [mul_le_mul_of_nonneg_right b1 J0.le]
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, x p - x q⟫ = ⟪n, x p - x 3⟫ - ⟪n, x q - x 3⟫ := fun n p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have eq : ∀ {t : Finset (Fin 7)} {n : ℝ³} (_ : IsOuterNormal x t n) (p q : Fin 7), p ∈ t → q ∈ t → ⟪n, x p - x 3⟫ = ⟪n, x q - x 3⟫ := fun h p q hp hq => by
    rw [inner_sub_right, inner_sub_right, (h q hq p).1 hp]
  have lt : ∀ {t : Finset (Fin 7)} {n : ℝ³} (_ : IsOuterNormal x t n) (p q : Fin 7), p ∉ t → q ∈ t → ⟪n, x p - x 3⟫ < ⟪n, x q - x 3⟫ := fun h p q hp hq => by
    rw [inner_sub_right, inner_sub_right]; linarith [(h q hq p).2 hp]
  have z3 : ∀ n : ℝ³, ⟪n, x 3 - x 3⟫ = 0 := fun n => by rw [sub_self, inner_zero_right]
  -- the face `016`
  have g0 : 0 < ⟪V 0, x 6 - x 3⟫ := z3 (V 0) ▸ lt W.b0 3 6 (by decide) (by decide)
  obtain ⟨H, hH⟩ : ∃ H, ⟪V 0, x 5 - x 3⟫ = H * ⟪V 0, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g0.ne').symm⟩
  obtain ⟨s, hs⟩ : ∃ s, ⟪V 0, x 4 - x 3⟫ = s * ⟪V 0, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ g0.ne').symm⟩
  have s1 : s < 1 := by
    have h := lt W.b0 4 6 (by decide) (by decide)
    rw [hs] at h
    exact lt_of_mul_lt_mul_right (a := ⟪V 0, x 6 - x 3⟫) (by linarith) g0.le
  have eA : J * H + c * s + k = 1 := by
    have h := (ev (V 0)).2.1
    rw [eq W.b0 0 6 (by decide) (by decide), hH, hs] at h
    exact mul_right_cancel₀ g0.ne' (by linear_combination -h)
  obtain ⟨z, zm, zU, zH, zV⟩ := exists_z b0 k0 J0 c0 Jc bJ y4 s1 eA
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, ∀ t, w t = -(1 + t) • (x 5 - x 3) + b • (x 4 - x 3) - z • (x 6 - x 3) := ⟨_, fun _ => rfl⟩
  have iw : ∀ n t, ⟪n, w t⟫ = -(1 + t) * ⟪n, x 5 - x 3⟫ + b * ⟪n, x 4 - x 3⟫ - z * ⟪n, x 6 - x 3⟫ := fun n t => by
    rw [hw, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have near : ∀ n : ℝ³, 0 < ⟪n, w 0⟫ → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪n, w t⟫ := fun n h => by
    have c : Continuous fun t => ⟪n, w t⟫ := by simp only [iw]; fun_prop
    exact ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have near' : ∀ n : ℝ³, ⟪n, w 0⟫ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪n, w t⟫ < 0 := fun n h => by
    have c : Continuous fun t => ⟪n, w t⟫ := by simp only [iw]; fun_prop
    exact ((c.tendsto 0).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have U0n : ⟪U 0, w 0⟫ < 0 := by
    have p0 : 0 < ⟪U 0, x 5 - x 3⟫ := z3 (U 0) ▸ lt W.a0 3 5 (by decide) (by decide)
    have e1 := lt W.a0 4 5 (by decide) (by decide)
    have A := (ev (U 0)).2.1
    have B := (ev (U 0)).2.2
    rw [eq W.a0 0 5 (by decide) (by decide)] at A
    rw [eq W.a0 1 5 (by decide) (by decide)] at B
    rw [iw]
    generalize ⟪U 0, x 5 - x 3⟫ = p at *
    generalize ⟪U 0, x 4 - x 3⟫ = e at *
    generalize ⟪U 0, x 6 - x 3⟫ = g at *
    have gp : 0 < g := by
      by_contra h
      have h := not_lt.1 h
      have h1 : 0 < c * e := by linarith [mul_pos (sub_pos.2 J1) p0, mul_nonneg k0.le (neg_nonneg.2 h)]
      have h2 := mul_pos d0 (pos_of_mul_pos_right h1 c0.le)
      linarith [mul_pos (sub_pos.2 i1) p0, mul_nonneg f0.le (neg_nonneg.2 h)]
    have h1 := mul_lt_mul_of_pos_left e1 b0
    have h2 := mul_le_mul_of_nonneg_right b1 p0.le
    have h3 := mul_pos (m0.trans zm) gp
    linarith
  have U1n : ⟪U 1, w 0⟫ < 0 := by
    have p0 : 0 < ⟪U 1, x 5 - x 3⟫ := z3 (U 1) ▸ lt W.a1 3 5 (by decide) (by decide)
    have C := (ev (U 1)).1
    have B := (ev (U 1)).2.2
    rw [eq W.a1 2 5 (by decide) (by decide)] at C
    rw [eq W.a1 1 5 (by decide) (by decide)] at B
    rw [iw]
    generalize ⟪U 1, x 5 - x 3⟫ = p at *
    generalize ⟪U 1, x 4 - x 3⟫ = e at *
    generalize ⟪U 1, x 6 - x 3⟫ = g at *
    have gp : 0 ≤ g := by
      have h : (b * f - d * m) * g = (b * (1 - i) - d * (a - 1)) * p := by linear_combination -b * B - d * C
      exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg (sub_nonneg.2 K) p0.le) L0
    linarith [mul_pos a0 p0, mul_nonneg (sub_pos.2 zm).le gp]
  have V0n : ⟪V 0, w 0⟫ < 0 := by
    rw [iw, hH, hs]
    linarith [mul_pos (sub_pos.2 zH) g0]
  have V1n : ⟪V 1, w 0⟫ < 0 := by
    have p0 : 0 < ⟪V 1, x 6 - x 3⟫ := z3 (V 1) ▸ lt W.b1 3 6 (by decide) (by decide)
    have C := (ev (V 1)).1
    rw [eq W.b1 2 6 (by decide) (by decide)] at C
    rw [iw]
    linarith [mul_pos a0 p0, mul_pos (sub_pos.2 zm) p0]
  have U4p : 0 < ⟪U 4, w 0⟫ := by
    have p0 : 0 < ⟪U 4, x 5 - x 3⟫ := z3 (U 4) ▸ lt W.a4 3 5 (by decide) (by decide)
    have A := (ev (U 4)).2.1
    rw [eq W.a4 0 5 (by decide) (by decide), eq W.a4 4 5 (by decide) (by decide)] at A
    rw [iw, eq W.a4 4 5 (by decide) (by decide)]
    refine pos_of_mul_pos_right (a := k) ?_ k0.le
    linear_combination (-z) * A + mul_pos (sub_pos.2 zU) p0
  have V4p : 0 < ⟪V 4, w 0⟫ := by
    have p0 : 0 < ⟪V 4, x 6 - x 3⟫ := z3 (V 4) ▸ lt W.b4 3 6 (by decide) (by decide)
    have A := (ev (V 4)).2.1
    rw [eq W.b4 0 6 (by decide) (by decide), eq W.b4 4 6 (by decide) (by decide)] at A
    rw [iw, eq W.b4 4 6 (by decide) (by decide)]
    refine pos_of_mul_pos_right (a := J) ?_ J0.le
    linear_combination -A + mul_pos (sub_pos.2 zV) p0
  have U2p : 0 < ⟪U 2, w 0⟫ := by
    have g0 : ⟪U 2, x 6 - x 3⟫ < 0 := by simpa only [z3] using lt W.a2 6 3 (by decide) (by decide)
    have C := (ev (U 2)).1
    rw [eq W.a2 2 3 (by decide) (by decide), eq W.a2 5 3 (by decide) (by decide), z3] at C
    rw [iw, eq W.a2 5 3 (by decide) (by decide), z3]
    linarith [mul_pos_of_neg_of_neg (sub_neg.2 zm) g0]
  have V2p : ∀ t, 0 < t → 0 < ⟪V 2, w t⟫ := fun t t0 => by
    have p0 : ⟪V 2, x 5 - x 3⟫ < 0 := by simpa only [z3] using lt W.b2 5 3 (by decide) (by decide)
    have C := (ev (V 2)).1
    rw [eq W.b2 2 3 (by decide) (by decide), eq W.b2 6 3 (by decide) (by decide), z3] at C
    rw [iw, eq W.b2 6 3 (by decide) (by decide), z3]
    linarith [mul_neg_of_pos_of_neg t0 p0]
  obtain ⟨t, t0, h0, h1, h2, h4, h5, h6, h9⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((near' _ U0n).and ((near' _ U1n).and ((near _ U2p).and
    ((near _ U4p).and ((near' _ V0n).and ((near' _ V1n).and (near _ V4p)))))))).exists
  have h7 := V2p t t0
  refine ⟨w t, outline_of W (fun e => ?_) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)⟩
  · rw [e, inner_zero_right] at h7; exact lt_irrefl _ h7
  · fin_cases j
    exacts [h4, h2, h7, h9]
  · fin_cases j
    exacts [h0, h1, h6, h5]

/-- The lines `56` and `02` meet. -/
theorem plane (W : Ring x U V a b m i d f J c k) (D : c * (a - 1 - m) = b * (J + k - 1)) :
    ((b * J + c) / (b + c * a)) • x 5 + (1 - (b * J + c) / (b + c * a)) • x 6 = (b / (b + c * a)) • x 0 + (1 - b / (b + c * a)) • x 2 := by
  obtain ⟨a0, b0, -⟩ := W.pos
  have S0 : 0 < b + c * a := add_pos b0 (mul_pos W.c0 a0)
  have e0 : x 0 = x 3 + (J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)) := by rw [← W.hA]; abel
  have e5 : x 5 = x 3 + (a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3)) := by rw [← W.hm]; abel
  have key : (b * J + c) • x 5 + (b + c * a - (b * J + c)) • x 6 = b • x 0 + (c * a) • x 2 := by
    have h1 : b • x 0 = b • x 3 + (b * J) • (x 5 - x 3) + (b * c) • (x 4 - x 3) + (b * k) • (x 6 - x 3) := by
      conv_lhs => rw [e0]
      module
    have h2 : c • x 5 = c • x 3 + (c * a) • (x 2 - x 3) + (b * c) • (x 4 - x 3) - (c * m) • (x 6 - x 3) := by
      conv_lhs => rw [e5]
      module
    have h3 : b + c * a - (b * J + c) = b * k + c * m := by linear_combination D
    have h4 : (c * a : ℝ) = b * k + c * m - b + (b * J + c) := by linear_combination D
    rw [h1, h3, add_smul, h2, h4]
    module
  have h : ∀ v w : ℝ³, (b + c * a) • v = (b + c * a) • w → v = w := fun v w h => smul_right_injective ℝ³ S0.ne' h
  refine h _ _ ?_
  simp only [smul_add, smul_smul, mul_sub, mul_div_cancel₀ _ S0.ne', mul_one, add_sub_cancel_left]
  exact key

theorem injective (W : Ring x U V a b m i d f J c k) : Function.Injective x := by
  obtain ⟨s, hB⟩ := AnglesOfABipyramid.bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  exact hB.hx

end PlaneQuadrilateralOutline

open PlaneQuadrilateralOutline in
theorem solidWithAPlaneQuadrilateralOutlineIsLocallyRupert : SolidWithAPlaneQuadrilateralOutlineIsLocallyRupert := by
  intro x u r l μ hx hr h P A
  refine solid (x := fun j => A (x j)) (A.injective.comp hx) hr (PairOfOutlines.outline_map A h) (l := l) (μ := μ) ?_
  simpa only [map_add, map_smul] using congrArg A P

open PlaneQuadrilateralOutline in
theorem bipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert : BipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert := by
  intro x U V a b m i d f J c k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 hb bJ y4 K D A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨u, h⟩ := outline W hb bJ y4 K
  exact solidWithAPlaneQuadrilateralOutlineIsLocallyRupert x u ![0, 5, 2, 6] _ _ (injective W) (by decide) h (plane W D) A

namespace PlaneQuadrilateralOutline

/-! ### An example -/

/-- A solid whose vertices `0`, `2`, `5`, `6` lie in a plane. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[3/5, 4/3, 1/5], !₂[2/5, -1/24, 6/7], !₂[80/87, -20/87, 10/87], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[967/686, 468/1715, 1], !₂[1, 0, 7/10], !₂[0, -1/2, -1], !₂[0, 0, -1], !₂[1, 1, -14/3]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[188/469, 984/2345, 1], !₂[-59/784, -1017/245, 1], !₂[-1, -4, 0], !₂[-1, 0, 0], !₂[-8/9, 1, 1]]

theorem outer_of_values {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `exX` satisfies all hypotheses of `BipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert`. So all its linear images are locally Rupert. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine MinimalityExtra.bipyramidWithARingVertexInThePlaneOfTheApexesIsLocallyRupert exX exU exV (87/80) (1/4) (1/8) (2/5) (1/24) (6/7) (3/5) (4/3) (1/5)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
  case u0 =>
    refine outer_of_values (v := 967/686) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine outer_of_values (v := 0) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine outer_of_values (v := 1) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals ext l; fin_cases l <;> norm_num [exX]

end PlaneQuadrilateralOutline

end MinimalityExtra
