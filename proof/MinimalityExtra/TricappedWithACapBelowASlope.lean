module

public import MinimalityExtra.TricappedSweepViews
public import MinimalityExtra
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# A tetrahedron with three caps, one of them below a slope

Proof of `TricappedWithCapBelowSlopeLocally` and of its metric version `isLocallyRupert_of_tie`, and an example.

The sweep of views goes up to the first of the walls `R1` and `Rb`.
* `exit_R1`: the views after the wall `R1`, where the face `025` disappears.
* `exit_Rb`: the views after the wall `Rb`, where the face `035` appears.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront

namespace Minimality.TricappedSweep

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {j R t : ℝ}

/-! ### The corners in coordinates -/

/-- The coordinates of the vertices `0`, …, `5` with respect to the edges from the hub to the base. -/
noncomputable def pt (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![b 3 1 / D d b 3 1 2, b 3 2 / D d b 3 1 2, -(d 3) / D d b 3 1 2], ![-(d 1) / D d b 1 2 3, b 1 2 / D d b 1 2 3, b 1 3 / D d b 1 2 3], 0]

theorem side_pt (F : Frame x d b e f g) (a c : Fin 7) (ha : a ≠ 6) (hc : c ≠ 6) : x c - x a = vec x (pt d b c) - vec x (pt d b a) := by
  have key : ∀ a : Fin 7, a ≠ 6 → x a - x 0 = vec x (pt d b a) := by
    intro a ha
    have h4 : x 4 - x 0 = vec x (pt d b 4) := by
      have D3 := F.T.ck.D0.ne'
      have h := congrArg (fun z => (D d b 3 1 2)⁻¹ • z) F.T.ck.eq
      simp only [smul_smul, inv_mul_cancel₀ D3, one_smul] at h
      rw [h]; simp only [vec, pt, Matrix.cons_val]; module
    have h5 : x 5 - x 0 = vec x (pt d b 5) := by
      have D1 := F.T.ci.D0.ne'
      have h := congrArg (fun z => (D d b 1 2 3)⁻¹ • z) F.T.ci.eq
      simp only [smul_smul, inv_mul_cancel₀ D1, one_smul] at h
      rw [h]; simp only [vec, pt, Matrix.cons_val]; module
    fin_cases a
    · simp [vec, pt]
    · simp [vec, pt]
    · simp [vec, pt]
    · simp [vec, pt]
    · exact h4
    · exact h5
    · exact absurd rfl ha
  rw [← key a ha, ← key c hc]; abel

theorem rot (a b' c u : ℝ³) : MinimalityExtra.det3 (b' - a) (c - b') u = MinimalityExtra.det3 (c - b') (a - c) u := by
  simp only [MinimalityExtra.det3, PiLp.sub_apply]; ring

theorem zero_turn {a b' u z : ℝ³} (h : MinimalityExtra.det3 a b' z = 0) : 0 ≤ MinimalityExtra.det3 a b' u * MinimalityExtra.det3 a b' z := by
  rw [h, mul_zero]

/-! ### Limits after a wall -/

theorem cont_ht (j : ℝ) (n : Fin 7) : Continuous fun R => ht x j R n := by unfold ht sv; fun_prop

theorem after {p : ℝ → ℝ} (c : Continuous p) (h : 0 < p t) : ∀ᶠ R in 𝓝[>] t, 0 < p R :=
  (c.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem gt_wall {c : ℝ} (h : c < t) : ∀ᶠ R in 𝓝[>] t, c < R := (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds

theorem lt_wall {c : ℝ} (h : t < c) : ∀ᶠ R in 𝓝[>] t, R < c := (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds

/-- The vector `w - l`. -/
theorem vec_z : vec x ![-1, 0, 1] = (x 3 - x 0) - (x 1 - x 0) := by simp only [vec, Matrix.cons_val]; module

/-- If `w - l` has the signs of the turns in the limit, then `1` is not higher than `3`. -/
theorem not_T {k : ℕ} {l : Fin (k + 3) → Fin 7} (inj : Function.Injective l) (hN : ¬ IsLocallyRupert (univ.image x)) (T : ht x j t 3 < ht x j t 1)
    (h : ∀ᶠ R in 𝓝[>] t, HasOutline x (sv x j R) l ∧ ∀ i, 0 ≤
      MinimalityExtra.det3 (x (l (i + 1)) - x (l i)) (x (l (i + 2)) - x (l (i + 1))) (sv x j R)
        * MinimalityExtra.det3 (x (l (i + 1)) - x (l i)) (x (l (i + 2)) - x (l (i + 1))) (vec x ![-1, 0, 1])) : False := by
  have k := limit inj hN _ h
  rw [inner_sv] at k
  simp only [Matrix.cons_val] at k
  linarith

/-! ### The wall `R1` -/

/-- The linear function of the face that is not a face of the solid: the plane through `5`, `2`, `4`. -/
noncomputable def fp (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : ℝ := (b 1 3 + d 3) / (b 3 1 * b 1 3 - d 3 * d 1)
noncomputable def fq (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : ℝ := (d 1 + b 3 1) / (b 3 1 * b 1 3 - d 3 * d 1)

/-- The five linear functions of the turns of the outline `1 3 5 2 4`. -/
noncomputable def forms (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![![1, 1 + 1 / b 1 2, 1], ![1 - 1 / d 1, 1, 1], ![1 + fp d b, 1, 1 + fq d b], ![1, 1, 1 - 1 / d 3], ![1, 1 + 1 / b 3 2, 1]]

theorem pentagon (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hN : ¬ IsLocallyRupert (univ.image x)) (hj : d 2 < j)
    (s : Rs d b j < R1 d b j) (hb : R1 d b j < Rb d b j) (h0 : R0 d b j < R1 d b j) (hc : R1 d b j < Rc d j) (k : Fin 3 → ℝ) (hk : ∀ i, 0 ≤ ev3 (forms d b i)
        k) :
    0 ≤ k 0 * ht x j (R1 d b j) 1 + k 1 * ht x j (R1 d b j) 2 + k 2 * ht x j (R1 d b j) 3 := by
  have j1 : 1 < j := S.h2.trans_lt hj
  have j0 : 0 < j := zero_lt_one.trans j1
  have P := F.T.ci.d0
  have d3 := F.T.ck.d0
  have B12 := F.T.ci.b0
  have B13 := F.T.ci.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  have D1 := F.T.ci.D0
  have D3 := F.T.ck.D0
  have δ0 : 0 < b 3 1 * b 1 3 - d 3 * d 1 := by have := F.T.ik; linarith
  have q0 : 0 < fq d b := div_pos (add_pos P B31) δ0
  have pq : fp d b < fq d b := div_lt_div_of_pos_right (by linarith [S.c13, r.b31]) δ0
  have e1 : fq d b * b 1 3 - fp d b * d 1 = 1 := by
    unfold fp fq
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_one_iff_eq δ0.ne']; ring
  have e2 : fp d b * b 3 1 - fq d b * d 3 = 1 := by
    unfold fp fq
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_one_iff_eq δ0.ne']; ring
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have p2 : ev3 (forms d b 2) (pt d b 5) = 1 := by
    simp only [ev3, forms, pt, Matrix.cons_val]
    field_simp
    rw [eD1]; linear_combination e1
  have p4 : ev3 (forms d b 2) (pt d b 4) = 1 := by
    simp only [ev3, forms, pt, Matrix.cons_val]
    field_simp
    rw [eD3]; linear_combination e2
  have h := limit (x := x) (j := j) (k := 2) (l := ![1, 3, 5, 2, 4]) (by decide) hN (vec x k) (t := R1 d b j) (by
    have ev : ∀ᶠ R in 𝓝[>] (R1 d b j), R1 d b j < R ∧ Rs d b j < R ∧ R < Rb d b j ∧ R0 d b j < R ∧ R < Rc d j :=
      Filter.Eventually.and self_mem_nhdsWithin ((gt_wall s).and ((lt_wall hb).and ((gt_wall h0).and (lt_wall hc))))
    refine ev.mono fun R ⟨r1, rs, rb, r0, rc⟩ => ?_
    obtain ⟨K, C⟩ := sweep_faces hS F S r hj rs (below_Rb F j0 rb.le)
    have R0' : 0 < R := (le_max_left _ _).trans_lt rs
    refine ⟨⟨sv_ne (R := R) F j0.ne', fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i
      exacts [edge K.f123 K.b136 1 3, edge K.f235 (C.b035 rb) 3 5, edge K.f235 (C.b025 r1) 5 2, edge (C.f124 rc) (C.b024 r0) 2 4,
        edge (C.f124 rc) K.b014 4 1]
    have pos : ∀ i, 0 < ev3 (forms d b i) (cu j R) := by
      intro i
      fin_cases i <;> simp only [ev3, forms, cu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      · have := div_pos j0 B12
        have e : 1 * -R + (1 + 1 / b 1 2) * j + 1 * (1 - j + R) = 1 + j / b 1 2 := by ring
        linarith
      · have := div_pos R0' P
        have e : (1 - 1 / d 1) * -R + 1 * j + 1 * (1 - j + R) = 1 + R / d 1 := by ring
        linarith
      · have at1 : 1 + R1 d b j * (fq d b - fp d b) + fq d b * (1 - j) = 1 + R1 d b j / d 1 := by
          have h13 : d 1 - b 1 3 ≠ 0 := (sub_pos.2 S.c13).ne'
          have m : R1 d b j * (d 1 - b 1 3) = (j - 1) * d 1 := by rw [R1, div_mul_cancel₀ _ h13]
          have key : R1 d b j * (fq d b - fp d b) - fq d b * (j - 1) = R1 d b j / d 1 := by
            rw [eq_div_iff P.ne']
            linear_combination (fq d b) * m + (R1 d b j) * e1
          linear_combination key
        have := mul_le_mul_of_nonneg_right r1.le (sub_pos.2 pq).le
        have := div_pos ((le_max_left _ _).trans_lt s) P
        have e : (1 + fp d b) * -R + 1 * j + (1 + fq d b) * (1 - j + R) = 1 + R * (fq d b - fp d b) + fq d b * (1 - j) := by ring
        linarith
      · have : (1 - j + R) / d 3 < 1 := (div_lt_one d3).2 (by unfold Rc at rc; linarith)
        have e : 1 * -R + 1 * j + (1 - 1 / d 3) * (1 - j + R) = 1 - (1 - j + R) / d 3 := by ring
        linarith
      · have := div_pos j0 B32
        have e : 1 * -R + (1 + 1 / b 3 2) * j + 1 * (1 - j + R) = 1 + j / b 3 2 := by ring
        linarith
    have T : ∀ (i : Fin 5) (p q r' : Fin 7), p ≠ 6 → q ≠ 6 → r' ≠ 6 → ev3 (forms d b i) (pt d b p) = 1 → ev3 (forms d b i) (pt d b q) = 1 →
        ev3 (forms d b i) (pt d b r') = 1 → 0 ≤ MinimalityExtra.det3 (x q - x p) (x r' - x q) (sv x j R) * MinimalityExtra.det3 (x q - x p) (x r' - x q)
            (vec x k) := by
      intro i p q r' hp hq hr e1 e2 e3
      rw [side_pt F p q hp hq, side_pt F q r' hq hr, sv_vec]
      exact turn (s := 0) e1 e2 e3 (Or.inl rfl) (mul_nonneg (pos i).le (hk i))
    fin_cases i
    · refine T 0 1 3 5 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · simp [ev3, forms, pt]
      · simp [ev3, forms, pt]
      · simp only [ev3, forms, pt, Matrix.cons_val]; field_simp; rw [eD1]; ring
    · refine T 1 3 5 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · simp [ev3, forms, pt]
      · simp only [ev3, forms, pt, Matrix.cons_val]; field_simp; rw [eD1]; ring
      · simp [ev3, forms, pt]
    · refine T 2 5 2 4 (by decide) (by decide) (by decide) p2 ?_ p4
      simp [ev3, forms, pt]
    · refine T 3 2 4 1 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · simp [ev3, forms, pt]
      · simp only [ev3, forms, pt, Matrix.cons_val]; field_simp; rw [eD3]; ring
      · simp [ev3, forms, pt]
    · refine T 4 4 1 3 (by decide) (by decide) (by decide) ?_ ?_ ?_
      · simp only [ev3, forms, pt, Matrix.cons_val]; field_simp; rw [eD3]; ring
      · simp [ev3, forms, pt]
      · simp [ev3, forms, pt])
  rwa [inner_sv] at h

/-- At the wall `R1` the vertex `0` or `3`, `1` are not in this order: there is no `j` for which this fails twice. -/
theorem once (F : Frame x d b e f g) (S : Shape d b) {j j' : ℝ} (ne : j ≠ j') (N : ht x j (R1 d b j) 3 = 0) (N' : ht x j' (R1 d b j') 3 = 0)
    (T : ht x j (R1 d b j) 1 = ht x j (R1 d b j) 2) (T' : ht x j' (R1 d b j') 1 = ht x j' (R1 d b j') 2) : False := by
  have P := F.T.ci.d0
  have h13 : 0 < d 1 - b 1 3 := sub_pos.2 S.c13
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = d 1 / (d 1 - b 1 3) := ⟨_, rfl⟩
  have κ1 : 1 < κ := by rw [eκ, one_lt_div h13]; linarith [F.T.ci.b1]
  obtain ⟨m, em⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = κ • zv x - yv x := ⟨_, rfl⟩
  have line : ∀ i : ℝ, sv x i (R1 d b i) = m + (i - 1) • q := by
    intro i
    have : R1 d b i = (i - 1) * κ := by rw [R1, eκ, mul_div_assoc]
    rw [this, sv, em, eq]
    simp only [yv, zv]; module
  have aff : ∀ v : ℝ³, ⟪v, sv x j (R1 d b j)⟫ = 0 → ⟪v, sv x j' (R1 d b j')⟫ = 0 → ⟪v, m⟫ = 0 ∧ ⟪v, q⟫ = 0 := by
    intro v h h'
    rw [line, inner_add_right, real_inner_smul_right] at h h'
    have k : (j - j') * ⟪v, q⟫ = 0 := by linear_combination h - h'
    have k := (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 ne)
    rw [k, mul_zero, add_zero] at h
    exact ⟨h, k⟩
  obtain ⟨w1, w2⟩ := aff (x 3 - x 0) N N'
  have diff : ∀ i R : ℝ, ⟪x 1 - x 2, sv x i R⟫ = ht x i R 1 - ht x i R 2 := fun i R => by
    simp only [ht, ← inner_sub_left]; congr 1; abel
  obtain ⟨t1, t2⟩ := aff (x 1 - x 2) (by rw [diff, T, sub_self]) (by rw [diff, T', sub_self])
  obtain ⟨s, es⟩ : ∃ s, s = q + (κ - 1) • m := ⟨_, rfl⟩
  have es' : s = -κ • (x 1 - x 2) + (κ - 1) • (x 3 - x 0) := by rw [es, eq, em]; simp only [yv, zv]; module
  have ks : ⟪x 3 - x 0, s⟫ = 0 := by rw [es, inner_add_right, real_inner_smul_right, w1, w2]; ring
  have kd : ⟪x 1 - x 2, s⟫ = 0 := by rw [es, inner_add_right, real_inner_smul_right, t1, t2]; ring
  have s0 : s = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    conv_lhs => arg 2; rw [es']
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ks, kd]; ring
  have k := congrArg (fun z => ⟪e, z⟫) (es'.symm.trans s0)
  simp only [inner_add_right, inner_sub_right e (x 1) (x 2), real_inner_smul_right, inner_zero_right, F.e3, mul_zero, add_zero] at k
  have k12 : ⟪e, x 1⟫ - ⟪e, x 2⟫ = 1 := by
    have a := F.e1
    have c := F.e2
    rw [inner_sub_right] at a c
    linarith
  rw [k12] at k
  linarith

theorem exit_R1 (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hN : ¬ IsLocallyRupert (univ.image x)) (hJ : b 1 2 ≤ b 3 2)
    (hj : d 2 < j)
    (tie : ht x j (RT x j) 5 < ht x j (RT x j) 3) (hb : R1 d b j < Rb d b j) (hc : R1 d b j ≠ Rc d j)
    (gen : ¬ (ht x j (R1 d b j) 3 = 0 ∧ ht x j (R1 d b j) 1 = ht x j (R1 d b j) 2)) : False := by
  have j1 : 1 < j := S.h2.trans_lt hj
  have j0 : 0 < j := zero_lt_one.trans j1
  have O := openings hS F S r hj
  have s : Rs d b j < R1 d b j := (Rs_lt F S r j1).2.1
  obtain ⟨X, T⟩ := both_pos F S r hJ j1 O tie hN (t := R1 d b j) le_rfl hb.le
  have h13 : 0 < d 1 - b 1 3 := sub_pos.2 S.c13
  -- `R0 < R1`
  have h0 : R0 d b j < R1 d b j := by
    have B31 := F.T.ck.b0
    rw [R0, R1, div_lt_div_iff₀ (sub_pos.2 r.b31) h13]
    have k : d 3 * d 1 < b 1 3 * b 3 1 := by have := F.T.ik; linarith
    have := mul_lt_mul_of_pos_left k (sub_pos.2 j1)
    linarith
  rcases lt_or_gt_of_ne hc with hc | hc
  swap
  · refine not_T (j := j) (t := R1 d b j) (k := 1) (l := ![2, 1, 3, 5]) (by decide) hN T ?_
    have ev : ∀ᶠ R in 𝓝[>] (R1 d b j), R1 d b j < R ∧ Rs d b j < R ∧ R < Rb d b j ∧ R0 d b j < R ∧ Rc d j < R :=
      Filter.Eventually.and self_mem_nhdsWithin ((gt_wall s).and ((lt_wall hb).and ((gt_wall h0).and (gt_wall hc))))
    refine ev.mono fun R ⟨r1, rs, rb, r0, rc⟩ => ?_
    obtain ⟨K, C⟩ := sweep_faces hS F S r hj rs (below_Rb F j0 rb.le)
    have R0' : 0 < R := (le_max_left _ _).trans_lt rs
    refine ⟨⟨sv_ne (R := R) F j0.ne', fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i
      exacts [edge K.f123 (C.b124 rc) 2 1, edge K.f123 K.b136 1 3, edge K.f235 (C.b035 rb) 3 5, edge K.f235 (C.b025 r1) 5 2]
    have P := F.T.ci.d0
    have B13 := F.T.ci.b1
    have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
    have D1 := F.T.ci.D0
    have ez : vec x ![-1, 0, 1] = x 3 - x 1 := by rw [vec_z]; abel
    fin_cases i
    · show 0 ≤ MinimalityExtra.det3 (x 1 - x 2) (x 3 - x 1) (sv x j R) * MinimalityExtra.det3 (x 1 - x 2) (x 3 - x 1) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [ez]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 3 - x 1) (x 5 - x 3) (sv x j R) * MinimalityExtra.det3 (x 3 - x 1) (x 5 - x 3) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [ez]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 5 - x 3) (x 2 - x 5) (sv x j R) * MinimalityExtra.det3 (x 5 - x 3) (x 2 - x 5) (vec x ![-1, 0, 1])
      rw [side_pt F 3 5 (by decide) (by decide), side_pt F 5 2 (by decide) (by decide), sv_vec]
      refine turn (f := ![1 - 1 / d 1, 1, 1]) (s := 0) (c := 1) (by simp [ev3, pt]) ?_ (by simp [ev3, pt]) (Or.inl rfl) ?_
      · simp only [ev3, pt, Matrix.cons_val]; field_simp; rw [eD1]; ring
      have a : ev3 ![1 - 1 / d 1, 1, 1] (cu j R) = 1 + R / d 1 := by simp only [ev3, cu, Matrix.cons_val]; ring
      have c : ev3 ![1 - 1 / d 1, 1, 1] ![-1, 0, 1] = 1 / d 1 := by simp only [ev3, Matrix.cons_val]; ring
      rw [a, c]
      exact mul_nonneg (by have := div_pos R0' P; linarith) (div_nonneg zero_le_one P.le)
    · show 0 ≤ MinimalityExtra.det3 (x 2 - x 5) (x 1 - x 2) (sv x j R) * MinimalityExtra.det3 (x 2 - x 5) (x 1 - x 2) (vec x ![-1, 0, 1])
      rw [side_pt F 5 2 (by decide) (by decide), side_pt F 2 1 (by decide) (by decide), sv_vec]
      refine turn (f := ![1, 1, 1 + 1 / b 1 3]) (s := 0) (c := 1) ?_ (by simp [ev3, pt]) (by simp [ev3, pt]) (Or.inl rfl) ?_
      · simp only [ev3, pt, Matrix.cons_val]; field_simp; rw [eD1]; ring
      have a : ev3 ![1, 1, 1 + 1 / b 1 3] (cu j R) = 1 + (1 - j + R) / b 1 3 := by simp only [ev3, cu, Matrix.cons_val]; ring
      have c : ev3 ![1, 1, 1 + 1 / b 1 3] ![-1, 0, 1] = 1 / b 1 3 := by simp only [ev3, Matrix.cons_val]; ring
      rw [a, c]
      have : 0 ≤ (1 - j + R) / b 1 3 := div_nonneg (by have := S.h3; unfold Rc at rc; linarith) B13.le
      exact mul_nonneg (by linarith) (div_nonneg zero_le_one B13.le)
  · have pent := pentagon hS F S r hN hj s hb h0 hc
    have P := F.T.ci.d0
    have d3 := F.T.ck.d0
    have B12 := F.T.ci.b0
    have B32 := F.T.ck.b1
    have c3 := S.h3
    have c12 := S.c12
    have δ0 : 0 < b 3 1 * b 1 3 - d 3 * d 1 := by have := F.T.ik; linarith
    have p0 : 0 < fp d b := div_pos (add_pos F.T.ci.b1 d3) δ0
    have pq : fp d b < fq d b := div_lt_div_of_pos_right (by linarith [S.c13, r.b31]) δ0
    have cpq := mul_le_mul_of_nonneg_left pq.le d3.le
    -- the two test vectors
    have a0 := pent ![1 - d 3, 0, d 3] (fun i => by
      fin_cases i <;> simp only [ev3, forms, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      · linarith
      · have : 0 ≤ (d 1 - 1 + d 3) / d 1 := div_nonneg (by linarith [S.h1]) P.le
        have e : (1 - 1 / d 1) * (1 - d 3) + 1 * 0 + 1 * d 3 = (d 1 - 1 + d 3) / d 1 := by field_simp; ring
        linarith
      · linarith
      · have e : 1 * (1 - d 3) + 1 * 0 + (1 - 1 / d 3) * d 3 = 0 := by field_simp; ring
        linarith
      · linarith)
    have a1 := pent ![1 + b 1 2 - d 3, -(b 1 2), d 3] (fun i => by
      fin_cases i <;> simp only [ev3, forms, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      · have e : 1 * (1 + b 1 2 - d 3) + (1 + 1 / b 1 2) * -(b 1 2) + 1 * d 3 = 0 := by field_simp; ring
        linarith
      · have : 0 ≤ (d 1 - 1 - b 1 2 + d 3) / d 1 := div_nonneg (by linarith) P.le
        have e : (1 - 1 / d 1) * (1 + b 1 2 - d 3) + 1 * -(b 1 2) + 1 * d 3 = (d 1 - 1 - b 1 2 + d 3) / d 1 := by field_simp; ring
        linarith
      · have := mul_nonneg p0.le (show 0 ≤ 1 + b 1 2 by linarith)
        linarith
      · have e : 1 * (1 + b 1 2 - d 3) + 1 * -(b 1 2) + (1 - 1 / d 3) * d 3 = 0 := by field_simp; ring
        linarith
      · have : b 1 2 / b 3 2 ≤ 1 := (div_le_one B32).2 hJ
        have e : 1 * (1 + b 1 2 - d 3) + (1 + 1 / b 3 2) * -(b 1 2) + 1 * d 3 = 1 - b 1 2 / b 3 2 := by ring
        linarith)
    simp only [Matrix.cons_val] at a0 a1
    have N0 : 0 ≤ ht x j (R1 d b j) 3 := by
      have := mul_nonneg (sub_nonneg.2 c3) (sub_pos.2 T).le
      linarith
    have E : ht x j (R1 d b j) 5 < ht x j (R1 d b j) 3 := by
      have h5 := cap_height F.T.ci j (R1 d b j)
      have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
      have keyE : D d b 1 2 3 * (ht x j (R1 d b j) 3 - ht x j (R1 d b j) 5)
          = ht x j (R1 d b j) 3 + d 1 * (ht x j (R1 d b j) 1 - ht x j (R1 d b j) 3) - b 1 2 * (ht x j (R1 d b j) 2 - ht x j (R1 d b j) 3) := by
        rw [mul_sub, h5, eD1]; ring
      refine sub_pos.1 (pos_of_mul_pos_right (a := D d b 1 2 3) ?_ F.T.ci.D0.le)
      rw [keyE]
      have := mul_pos (show 0 < d 1 - 1 - b 1 2 + d 3 by linarith) (sub_pos.2 T)
      linarith
    rcases lt_or_eq_of_le N0 with N | N
    · have ev : ∀ᶠ R in 𝓝[<] (R1 d b j), Rs d b j < R ∧ R < R1 d b j ∧ 0 < ht x j R 3 ∧ 0 < ht x j R 3 - ht x j R 5 ∧ 0 < ht x j R 2 - ht x j R 3
          ∧ 0 < ht x j R 1 - ht x j R 3 := by
        have k : ∀ {p : ℝ → ℝ}, Continuous p → 0 < p (R1 d b j) → ∀ᶠ R in 𝓝[<] (R1 d b j), 0 < p R := fun c h =>
          (c.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
        exact ((eventually_gt_nhds s).filter_mono nhdsWithin_le_nhds).and (Filter.Eventually.and self_mem_nhdsWithin
          ((k (cont_ht j 3) N).and ((k ((cont_ht j 3).sub (cont_ht j 5)) (sub_pos.2 E)).and
          ((k ((cont_ht j 2).sub (cont_ht j 3)) (sub_pos.2 X)).and (k ((cont_ht j 1).sub (cont_ht j 3)) (sub_pos.2 T))))))
      obtain ⟨R, r1, r2, rN, rE, rX, rT⟩ := ev.exists
      exact hN (continuation F S r hJ j1 O r1 r2 (r2.trans hb) ⟨sub_pos.1 rX, sub_pos.1 rT, rN, sub_pos.1 rE⟩)
    · -- the vertex `3` is level with the hub: then `d₃ = 1`, and `1`, `2` are level
      have c1 : d 3 = 1 := by
        refine le_antisymm (not_lt.1 fun h => ?_) c3
        have := mul_pos (sub_pos.2 h) (sub_pos.2 T)
        linarith
      obtain ⟨s', es⟩ : ∃ s' : ℝ, s' = min 1 (min (b 1 2) (min (d 1) (b 3 2))) := ⟨_, rfl⟩
      have s0 : 0 < s' := es ▸ lt_min one_pos (lt_min B12 (lt_min P B32))
      have m1 : s' ≤ 1 := es ▸ min_le_left _ _
      have m2 : s' ≤ b 1 2 := es ▸ (min_le_right _ _).trans (min_le_left _ _)
      have m3 : s' ≤ d 1 := es ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have m4 : s' ≤ b 3 2 := es ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have test : ∀ t : ℝ, -s' ≤ t → t ≤ s' → 0 ≤ t * ht x j (R1 d b j) 1 + -t * ht x j (R1 d b j) 2 := by
        intro t t1 t2
        have h := pent ![t, -t, 1] (fun i => by
          have q1 : ∀ c : ℝ, 0 < c → s' ≤ c → t / c ≤ 1 := fun c c0 h => (div_le_one c0).2 (t2.trans h)
          fin_cases i <;> simp only [ev3, forms, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          · have := q1 _ B12 m2
            have e : 1 * t + (1 + 1 / b 1 2) * -t + 1 * 1 = 1 - t / b 1 2 := by ring
            linarith
          · have := q1 _ P m3
            have e : (1 - 1 / d 1) * t + 1 * -t + 1 * 1 = 1 - t / d 1 := by ring
            linarith
          · have := mul_le_mul_of_nonneg_left (show -1 ≤ t by linarith) p0.le
            linarith
          · rw [c1]; norm_num
          · have := q1 _ B32 m4
            have e : 1 * t + (1 + 1 / b 3 2) * -t + 1 * 1 = 1 - t / b 3 2 := by ring
            linarith)
        simp only [Matrix.cons_val] at h
        rw [← N] at h
        linarith
      have u := test s' (by linarith) le_rfl
      have v := test (-s') le_rfl (by linarith)
      have k : s' * (ht x j (R1 d b j) 1 - ht x j (R1 d b j) 2) = 0 := by linarith
      exact gen ⟨N.symm, sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left s0.ne')⟩

/-! ### The wall `Rb` -/

/-- Near `j = d₂` the vertices `2` and `4` are above the hub at the wall `Rb`, if `1` and `2` are higher than `3` there. -/
theorem near_Rb (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b)
    (gm : 0 ≤ ⟪x 6 - x 0, (x 3 - x 0) - d 2 • yv x - d 1 • zv x⟫) :
    ∀ᶠ j in 𝓝[>] (d 2), ht x j (Rb d b j) 3 < ht x j (Rb d b j) 2 → ht x j (Rb d b j) 3 < ht x j (Rb d b j) 1 →
      0 < ht x j (Rb d b j) 2 ∧ 0 < ht x j (Rb d b j) 4 := by
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have B12 := F.T.ci.b0
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  have cont : ∀ n : Fin 7, Continuous fun j => ht x j (Rb d b j) n := fun n => by unfold ht sv Rb; fun_prop
  have ev : ∀ {p : ℝ → ℝ}, Continuous p → 0 < p (d 2) → ∀ᶠ j in 𝓝[>] (d 2), 0 < p j := fun c h => after c h
  -- at `j = d₂`
  have at2 : ht x (d 2) (Rb d b (d 2)) 3 ≤ ht x (d 2) (Rb d b (d 2)) 2 → ht x (d 2) (Rb d b (d 2)) 3 ≤ ht x (d 2) (Rb d b (d 2)) 1 →
      0 < ht x (d 2) (Rb d b (d 2)) 2 ∧ 0 < ht x (d 2) (Rb d b (d 2)) 4 := by
    intro X T
    obtain ⟨R, eR⟩ : ∃ R, R = Rb d b (d 2) := ⟨_, rfl⟩
    rw [← eR] at X T ⊢
    have R2 : d 2 < R := by
      rw [eR, Rb, lt_div_iff₀ B12]; exact mul_lt_mul_of_pos_left S.c12 d2
    have R21 : R < b 2 1 := by
      rw [eR, Rb, div_lt_iff₀ B12]; have := F.T.ij; linarith
    have R0' : 0 < R := d2.trans R2
    have h60 : 0 ≤ ht x (d 2) R 6 := by
      have e : ht x (d 2) R 6 = ⟪x 6 - x 0, (x 3 - x 0) - d 2 • yv x - d 1 • zv x⟫ + (R + d 1) * ⟪x 6 - x 0, zv x⟫ := by
        simp only [ht, sv, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
      rw [e]
      exact add_nonneg gm (mul_nonneg (by linarith) r.Mz)
    have h6 := cap_height F.T.cj (d 2) R
    have h4 := cap_height F.T.ck (d 2) R
    have eD2 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
    have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
    have k6 : D d b 2 1 3 * ht x (d 2) R 6 = (b 2 1 - d 2 + b 2 3) * ht x (d 2) R 3 + b 2 1 * (ht x (d 2) R 1 - ht x (d 2) R 3)
        - d 2 * (ht x (d 2) R 2 - ht x (d 2) R 3) := by rw [h6]; ring
    have k6' := mul_nonneg F.T.cj.D0.le h60
    rw [k6] at k6'
    have k4 : D d b 3 1 2 * ht x (d 2) R 4 = (b 3 1 + b 3 2 - d 3) * ht x (d 2) R 3 + b 3 2 * (ht x (d 2) R 2 - ht x (d 2) R 3)
        + b 3 1 * (ht x (d 2) R 1 - ht x (d 2) R 3) := by rw [h4]; ring
    have sq := sq_pos (R := R) F d2.ne'
    obtain ⟨N, eN⟩ : ∃ N, N = ht x (d 2) R 3 := ⟨_, rfl⟩
    obtain ⟨X', eX⟩ : ∃ X', X' = ht x (d 2) R 2 - ht x (d 2) R 3 := ⟨_, rfl⟩
    obtain ⟨T', eT⟩ : ∃ T', T' = ht x (d 2) R 1 - ht x (d 2) R 3 := ⟨_, rfl⟩
    rw [← eX, ← eT] at k6' sq k4
    rw [← eN] at k6' sq k4
    have X0 : 0 ≤ X' := by linarith
    have T0 : 0 ≤ T' := by linarith
    have e2 : ht x (d 2) R 2 = N + X' := by linarith
    rw [e2]
    have pos4 : 0 < D d b 3 1 2 * ht x (d 2) R 4 → 0 < ht x (d 2) R 4 := fun h => pos_of_mul_pos_right h F.T.ck.D0.le
    have c31 : 0 < b 3 1 + b 3 2 - d 3 := by linarith [r.b31]
    rcases le_or_gt 0 N with N0 | N0
    · have pos : 0 < N ∨ 0 < X' := by
        by_contra h
        push Not at h
        have en : N = 0 := le_antisymm h.1 N0
        have ex : X' = 0 := le_antisymm h.2 X0
        rw [en, ex] at sq
        have := mul_nonneg R0'.le T0
        linarith
      refine ⟨by rcases pos with h | h <;> linarith, pos4 ?_⟩
      rw [k4]
      have := mul_nonneg c31.le N0
      have := mul_nonneg B32.le X0
      have := mul_nonneg B31.le T0
      rcases pos with h | h
      · have := mul_pos c31 h; linarith
      · have := mul_pos B32 h; linarith
    · have s0 : 0 < b 2 1 - d 2 + b 2 3 := by linarith [r.b21]
      have XN : -N < X' := by
        have m1 := mul_nonneg R0'.le k6'
        have m2 := mul_pos B21 sq
        have key : (-N) * (b 2 1 + R * (b 2 1 - d 2 + b 2 3)) < X' * (d 2 * (b 2 1 - R)) := by linear_combination m1 + m2
        have c : d 2 * (b 2 1 - R) ≤ b 2 1 + R * (b 2 1 - d 2 + b 2 3) := by
          have := mul_le_mul_of_nonneg_right R2.le B21.le
          have := mul_nonneg R0'.le B23.le
          linarith
        have m3 := mul_le_mul_of_nonneg_left c (neg_nonneg.2 N0.le)
        exact lt_of_mul_lt_mul_right (m3.trans_lt key) (mul_pos d2 (sub_pos.2 R21)).le
      have X1 : 0 < X' := (neg_pos.2 N0).trans XN
      refine ⟨by linarith, pos4 ?_⟩
      rw [k4]
      refine pos_of_mul_pos_right (a := b 2 1) ?_ B21.le
      have m1 := mul_nonneg B31.le k6'
      have κ0 : 0 < b 2 1 * (b 3 2 - d 3) + b 3 1 * (d 2 - b 2 3) :=
        add_pos (mul_pos B21 (sub_pos.2 r.b32)) (mul_pos B31 (sub_pos.2 S.c23))
      have m2 := mul_pos κ0 (show 0 < X' + N by linarith)
      have m3 := mul_pos (add_pos (mul_pos B21 d3) (mul_pos B31 B23)) X1
      linear_combination m1 + m2 + m3
  by_cases h : ht x (d 2) (Rb d b (d 2)) 3 ≤ ht x (d 2) (Rb d b (d 2)) 2 ∧ ht x (d 2) (Rb d b (d 2)) 3 ≤ ht x (d 2) (Rb d b (d 2)) 1
  · obtain ⟨p2, p4⟩ := at2 h.1 h.2
    exact ((ev (cont 2) p2).and (ev (cont 4) p4)).mono fun _ k _ _ => k
  · rcases not_and_or.1 h with h | h <;> push Not at h
    · exact (ev ((cont 3).sub (cont 2)) (sub_pos.2 h)).mono fun j k X _ => absurd (sub_pos.1 k) (not_lt.2 X.le)
    · exact (ev ((cont 3).sub (cont 1)) (sub_pos.2 h)).mono fun j k _ T => absurd (sub_pos.1 k) (not_lt.2 T.le)

theorem exit_Rb (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hN : ¬ IsLocallyRupert (univ.image x)) (hJ : b 1 2 ≤ b 3 2)
    (hj : d 2 < j)
    (tie : ht x j (RT x j) 5 < ht x j (RT x j) 3) (hb : Rb d b j < R1 d b j) (h0 : Rb d b j ≠ R0 d b j) (hc : Rb d b j ≠ Rc d j)
    (near : ht x j (Rb d b j) 3 < ht x j (Rb d b j) 2 → ht x j (Rb d b j) 3 < ht x j (Rb d b j) 1 →
      0 < ht x j (Rb d b j) 2 ∧ 0 < ht x j (Rb d b j) 4) : False := by
  have j1 : 1 < j := S.h2.trans_lt hj
  have j0 : 0 < j := zero_lt_one.trans j1
  have O := openings hS F S r hj
  have s : Rs d b j < Rb d b j := (Rs_lt F S r j1).2.2.1
  obtain ⟨X, T⟩ := both_pos F S r hJ j1 O tie hN (t := Rb d b j) hb.le le_rfl
  obtain ⟨m0, W0⟩ := near X T
  have P := F.T.ci.d0
  have B12 := F.T.ci.b0
  have c12 := S.c12
  have c3 := S.h3
  have jR : j < Rb d b j := by rw [Rb, lt_div_iff₀ B12]; exact mul_lt_mul_of_pos_left c12 j0
  have u2 : Rb d b j * d 2 < j * b 2 1 := below_Rb F j0 le_rfl
  by_cases G : 0 < ht x j (Rb d b j) 3 ∧ ht x j (Rb d b j) 5 < ht x j (Rb d b j) 3
  · have ev : ∀ᶠ R in 𝓝[<] (Rb d b j), Rs d b j < R ∧ R < Rb d b j ∧ 0 < ht x j R 3 ∧ 0 < ht x j R 3 - ht x j R 5 ∧ 0 < ht x j R 2 - ht x j R 3
        ∧ 0 < ht x j R 1 - ht x j R 3 := by
      have k : ∀ {p : ℝ → ℝ}, Continuous p → 0 < p (Rb d b j) → ∀ᶠ R in 𝓝[<] (Rb d b j), 0 < p R := fun c h =>
        (c.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
      exact ((eventually_gt_nhds s).filter_mono nhdsWithin_le_nhds).and (Filter.Eventually.and self_mem_nhdsWithin
        ((k (cont_ht j 3) G.1).and ((k ((cont_ht j 3).sub (cont_ht j 5)) (sub_pos.2 G.2)).and
        ((k ((cont_ht j 2).sub (cont_ht j 3)) (sub_pos.2 X)).and (k ((cont_ht j 1).sub (cont_ht j 3)) (sub_pos.2 T))))))
    obtain ⟨R, r1, r2, rN, rE, rX, rT⟩ := ev.exists
    exact hN (continuation F S r hJ j1 O r1 (r2.trans hb) r2 ⟨sub_pos.1 rX, sub_pos.1 rT, rN, sub_pos.1 rE⟩)
  -- `X > T`, and `4` is higher than `1`
  have h5 := cap_height F.T.ci j (Rb d b j)
  have h4 := cap_height F.T.ck j (Rb d b j)
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have keyE : D d b 1 2 3 * (ht x j (Rb d b j) 3 - ht x j (Rb d b j) 5)
      = ht x j (Rb d b j) 3 + d 1 * (ht x j (Rb d b j) 1 - ht x j (Rb d b j) 3) - b 1 2 * (ht x j (Rb d b j) 2 - ht x j (Rb d b j) 3) := by
    rw [mul_sub, h5, eD1]; ring
  have sq := sq_pos (R := Rb d b j) F j0.ne'
  have low : ht x j (Rb d b j) 3 ≤ 0 ∨ ht x j (Rb d b j) 3 - ht x j (Rb d b j) 5 ≤ 0 := by
    by_contra h
    push Not at h
    exact G ⟨h.1, sub_pos.1 h.2⟩
  have TX : ht x j (Rb d b j) 1 - ht x j (Rb d b j) 3 < ht x j (Rb d b j) 2 - ht x j (Rb d b j) 3 := by
    have T' := sub_pos.2 T
    rcases low with h | h
    · have := mul_le_mul_of_nonneg_right jR.le T'.le
      refine lt_of_mul_lt_mul_left (a := j) ?_ j0.le
      linarith
    · have k := mul_nonpos_of_nonneg_of_nonpos F.T.ci.D0.le h
      rw [keyE] at k
      have t1 := mul_le_mul_of_nonneg_right (show j + d 1 ≤ Rb d b j + b 1 2 + (d 1 - b 1 2) by linarith) T'.le
      have t2 := mul_lt_mul_of_pos_right (show j + b 1 2 < Rb d b j + d 1 by linarith) T'
      refine lt_of_mul_lt_mul_left (a := j + b 1 2) ?_ (by linarith)
      linear_combination sq + t2 + k
  have W1 : ht x j (Rb d b j) 1 < ht x j (Rb d b j) 4 := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := D d b 3 1 2) ?_ F.T.ck.D0.le)
    have key : D d b 3 1 2 * (ht x j (Rb d b j) 4 - ht x j (Rb d b j) 1)
        = b 3 2 * ((ht x j (Rb d b j) 2 - ht x j (Rb d b j) 3) - (ht x j (Rb d b j) 1 - ht x j (Rb d b j) 3))
          - (1 - d 3) * (ht x j (Rb d b j) 1 - ht x j (Rb d b j) 3) - ht x j (Rb d b j) 3 := by
      rw [mul_sub, h4, eD3]; ring
    rw [key]
    have T' := sub_pos.2 T
    have B32 := F.T.ck.b1
    have c31 := mul_nonneg (sub_nonneg.2 c3) T'.le
    rcases low with h | h
    · have := mul_pos B32 (sub_pos.2 TX)
      linarith
    · have k := mul_nonpos_of_nonneg_of_nonpos F.T.ci.D0.le h
      rw [keyE] at k
      have t4 := mul_nonneg (sub_nonneg.2 hJ) (sub_pos.2 TX).le
      have t5 := mul_pos (show 0 < d 1 + d 3 - 1 - b 1 2 by linarith [S.h1]) T'
      linarith
  -- views after the wall
  have base : ∀ᶠ R in 𝓝[>] (Rb d b j), Rb d b j < R ∧ Rs d b j < R ∧ R < R1 d b j ∧ R * d 2 < j * b 2 1 ∧ ht x j R 3 < ht x j R 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ((gt_wall s).and ((lt_wall hb).and (Filter.Eventually.and ?_ ?_)))
    · exact (after (p := fun R => j * b 2 1 - R * d 2) (by fun_prop) (sub_pos.2 u2)).mono fun _ h => sub_pos.1 h
    · exact (after ((cont_ht j 1).sub (cont_ht j 3)) (sub_pos.2 T)).mono fun _ h => sub_pos.1 h
  have heights : ∀ᶠ R in 𝓝[>] (Rb d b j), 0 < ht x j R 2 ∧ 0 < ht x j R 4 ∧ ht x j R 1 < ht x j R 2 ∧ ht x j R 1 < ht x j R 4 := by
    refine (after (cont_ht j 2) m0).and ((after (cont_ht j 4) W0).and (Filter.Eventually.and ?_ ?_))
    · exact (after ((cont_ht j 2).sub (cont_ht j 1)) (sub_pos.2 (show ht x j (Rb d b j) 1 < ht x j (Rb d b j) 2 by linarith))).mono fun _ h => sub_pos.1 h
    · exact (after ((cont_ht j 4).sub (cont_ht j 1)) (sub_pos.2 W1)).mono fun _ h => sub_pos.1 h
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  have eD : vec x ![-1, 0, 1] = x 3 - x 1 := by rw [vec_z]; abel
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne hc with hc | hc
  · refine not_T (j := j) (t := Rb d b j) (k := 1) (l := ![0, 4, 1, 3]) (by decide) hN T ?_
    refine (base.and ((lt_wall h0).and (lt_wall hc))).mono fun R ⟨⟨rb, rs, r1, ru, rT⟩, r0, rc⟩ => ?_
    obtain ⟨K, C⟩ := sweep_faces hS F S r hj rs ru
    have R0' : 0 < R := (le_max_left _ _).trans_lt rs
    refine ⟨⟨sv_ne (R := R) F j0.ne', fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i
      exacts [edge (C.f024 r0) K.b014 0 4, edge (C.f124 rc) K.b014 4 1, edge K.f123 K.b136 1 3, edge (C.f035 rb) K.b036 3 0]
    fin_cases i
    · show 0 ≤ MinimalityExtra.det3 (x 4 - x 0) (x 1 - x 4) (sv x j R) * MinimalityExtra.det3 (x 4 - x 0) (x 1 - x 4) (vec x ![-1, 0, 1])
      rw [side_pt F 0 4 (by decide) (by decide), side_pt F 4 1 (by decide) (by decide), sv_vec]
      refine turn (f := ![0, d 3 / b 3 2, 1]) (s := pt d b 3) (c := 0) (by simp [ev3, pt]) ?_ (by simp [ev3, pt])
        (Or.inr ⟨rfl, by simp [pt], by simp [ev3, pt]⟩) ?_
      · simp only [ev3, pt, Matrix.cons_val]; field_simp; ring
      have a : ev3 ![0, d 3 / b 3 2, 1] (cu j R) = R - (j * (1 - d 3 / b 3 2) - 1) := by simp only [ev3, cu, Matrix.cons_val]; ring
      have c : ev3 ![0, d 3 / b 3 2, 1] ![-1, 0, 1] = 1 := by simp [ev3]
      rw [a, c, mul_one]
      exact sub_nonneg.2 ((le_max_right _ _).trans rs.le)
    · show 0 ≤ MinimalityExtra.det3 (x 1 - x 4) (x 3 - x 1) (sv x j R) * MinimalityExtra.det3 (x 1 - x 4) (x 3 - x 1) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [eD]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 3 - x 1) (x 0 - x 3) (sv x j R) * MinimalityExtra.det3 (x 3 - x 1) (x 0 - x 3) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [eD]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 0 - x 3) (x 4 - x 0) (sv x j R) * MinimalityExtra.det3 (x 0 - x 3) (x 4 - x 0) (vec x ![-1, 0, 1])
      rw [rot (x 3) (x 0) (x 4), rot (x 3) (x 0) (x 4), side_pt F 0 4 (by decide) (by decide), side_pt F 4 3 (by decide) (by decide), sv_vec]
      refine turn (f := ![1, -(b 3 1 / b 3 2), 0]) (s := pt d b 1) (c := 0) (by simp [ev3, pt]) ?_ (by simp [ev3, pt])
        (Or.inr ⟨rfl, by simp [pt], by simp [ev3, pt]⟩) ?_
      · simp only [ev3, pt, Matrix.cons_val]; field_simp; ring
      have a : ev3 ![1, -(b 3 1 / b 3 2), 0] (cu j R) = -(R + b 3 1 / b 3 2 * j) := by simp only [ev3, cu, Matrix.cons_val]; ring
      have c : ev3 ![1, -(b 3 1 / b 3 2), 0] ![-1, 0, 1] = -1 := by simp [ev3]
      rw [a, c, neg_mul_neg, mul_one]
      exact add_nonneg R0'.le (mul_nonneg (div_nonneg B31.le B32.le) j0.le)
  · obtain ⟨R, ⟨⟨rb, rs, r1, ru, rT⟩, rm, rW, r12, r14⟩, r0, rc⟩ := ((base.and heights).and ((lt_wall h0).and (gt_wall hc))).exists
    exact hN (has_two_peaks hS F S r hj rs ru rb rT rm rW (Or.inl ⟨r0, rc, r12⟩))
  · obtain ⟨R, ⟨⟨rb, rs, r1, ru, rT⟩, rm, rW, r12, r14⟩, r0, rc⟩ := ((base.and heights).and ((gt_wall h0).and (lt_wall hc))).exists
    exact hN (has_two_peaks hS F S r hj rs ru rb rT rm rW (Or.inr ⟨r0, rc, r1, r14⟩))
  · refine not_T (j := j) (t := Rb d b j) (k := 1) (l := ![0, 2, 1, 3]) (by decide) hN T ?_
    refine (base.and ((gt_wall h0).and (gt_wall hc))).mono fun R ⟨⟨rb, rs, r1, ru, rT⟩, r0, rc⟩ => ?_
    obtain ⟨K, C⟩ := sweep_faces hS F S r hj rs ru
    have R0' : 0 < R := (le_max_left _ _).trans_lt rs
    refine ⟨⟨sv_ne (R := R) F j0.ne', fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i
      exacts [edge (C.f025 r1) (C.b024 r0) 0 2, edge K.f123 (C.b124 rc) 2 1, edge K.f123 K.b136 1 3, edge (C.f035 rb) K.b036 3 0]
    fin_cases i
    · show 0 ≤ MinimalityExtra.det3 (x 2 - x 0) (x 1 - x 2) (sv x j R) * MinimalityExtra.det3 (x 2 - x 0) (x 1 - x 2) (vec x ![-1, 0, 1])
      rw [side_pt F 0 2 (by decide) (by decide), side_pt F 2 1 (by decide) (by decide), sv_vec]
      refine turn (f := ![0, 0, 1]) (s := pt d b 3) (c := 0) (by simp [ev3, pt]) (by simp [ev3, pt]) (by simp [ev3, pt])
        (Or.inr ⟨rfl, by simp [pt], by simp [ev3, pt]⟩) ?_
      have a : ev3 ![0, 0, 1] (cu j R) = 1 - j + R := by simp [ev3, cu]
      have c : ev3 ![0, 0, 1] ![-1, 0, 1] = 1 := by simp [ev3]
      rw [a, c, mul_one]
      unfold Rc at rc; linarith
    · show 0 ≤ MinimalityExtra.det3 (x 1 - x 2) (x 3 - x 1) (sv x j R) * MinimalityExtra.det3 (x 1 - x 2) (x 3 - x 1) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [eD]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 3 - x 1) (x 0 - x 3) (sv x j R) * MinimalityExtra.det3 (x 3 - x 1) (x 0 - x 3) (vec x ![-1, 0, 1])
      exact zero_turn (by rw [eD]; simp only [MinimalityExtra.det3]; ring)
    · show 0 ≤ MinimalityExtra.det3 (x 0 - x 3) (x 2 - x 0) (sv x j R) * MinimalityExtra.det3 (x 0 - x 3) (x 2 - x 0) (vec x ![-1, 0, 1])
      rw [rot (x 3) (x 0) (x 2), rot (x 3) (x 0) (x 2), side_pt F 0 2 (by decide) (by decide), side_pt F 2 3 (by decide) (by decide), sv_vec]
      refine turn (f := ![1, 0, 0]) (s := pt d b 1) (c := 0) (by simp [ev3, pt]) (by simp [ev3, pt]) (by simp [ev3, pt])
        (Or.inr ⟨rfl, by simp [pt], by simp [ev3, pt]⟩) ?_
      have a : ev3 ![1, 0, 0] (cu j R) = -R := by simp [ev3, cu]
      have c : ev3 ![1, 0, 0] ![-1, 0, 1] = -1 := by simp [ev3]
      rw [a, c, neg_mul_neg, mul_one]
      exact R0'.le

/-! ### The theorem -/

/-- An affine function that is not identically zero is not zero just after `t`. -/
theorem ne_after {p q t : ℝ} (h : p ≠ 0 ∨ q * t ≠ 0 ∨ q ≠ 0) : ∀ᶠ j in 𝓝[>] t, p + q * j ≠ 0 := by
  have c : Continuous fun j : ℝ => p + q * j := by fun_prop
  by_cases h0 : p + q * t = 0
  · have q0 : q ≠ 0 := fun k => by
      subst k
      rcases h with h | h | h
      · exact h (by simpa using h0)
      · exact h (zero_mul t)
      · exact h rfl
    refine eventually_nhdsWithin_of_forall fun j (hj : t < j) k => ?_
    have : q * (j - t) = 0 := by linear_combination k - h0
    exact (mul_ne_zero q0 (sub_pos.2 hj).ne') this
  · exact (c.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-- **The metric version.** Instead of the condition with the slopes it is enough that `b₁₂ ≤ b₃₂`, and that `5` is lower than `3` in the view in which
`1`, `3` are level and `j = d₂` (`Tie`). -/
theorem isLocallyRupert_of_tie_frame (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (hJ : b 1 2 ≤ b 3 2) (tie : Tie x d)
    (hN : ¬ IsLocallyRupert (univ.image x)) : False := by
  have r := rows F hS.injective hN S
  have gm := gM hS F S hN
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have B12 := F.T.ci.b0
  have h13 : 0 < d 1 - b 1 3 := sub_pos.2 S.c13
  have α : d 1 / (d 1 - b 1 3) ≠ 0 := (div_pos P h13).ne'
  -- the walls are in general position near `d₂`
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = d 1 / (d 1 - b 1 3) := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = d 1 / b 1 2 := ⟨_, rfl⟩
  have κ1 : 1 < κ := by rw [eκ, one_lt_div h13]; linarith [F.T.ci.b1]
  have β1 : 1 < β := by rw [eβ, one_lt_div B12]; exact S.c12
  have eR1 : ∀ j, R1 d b j = (j - 1) * κ := fun j => by rw [R1, eκ, mul_div_assoc]
  have eRb : ∀ j, Rb d b j = j * β := fun j => by rw [Rb, eβ, mul_div_assoc]
  have w1 : ∀ᶠ j in 𝓝[>] (d 2), R1 d b j ≠ Rb d b j := by
    refine (ne_after (p := -κ) (q := κ - β) (Or.inl (by linarith))).mono fun j h k => h ?_
    rw [eR1, eRb] at k; linear_combination k
  have w2 : ∀ᶠ j in 𝓝[>] (d 2), R1 d b j ≠ Rc d j := by
    refine (ne_after (p := -κ - d 3 + 1) (q := κ - 1) (Or.inr (Or.inr (by linarith)))).mono fun j h k => h ?_
    rw [eR1, Rc] at k; linear_combination k
  have B31 := F.T.ck.b0
  have r31 : 0 < b 3 1 - d 3 := sub_pos.2 r.b31
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = b 3 1 / (b 3 1 - d 3) := ⟨_, rfl⟩
  have γ0 : 0 < γ := eγ ▸ div_pos B31 r31
  have eR0 : ∀ j, R0 d b j = (j - 1) * γ := fun j => by rw [R0, eγ, mul_div_assoc]
  have w3 : ∀ᶠ j in 𝓝[>] (d 2), Rb d b j ≠ R0 d b j := by
    refine (ne_after (p := γ) (q := β - γ) (Or.inl γ0.ne')).mono fun j h k => h ?_
    rw [eRb, eR0] at k; linear_combination k
  have w4 : ∀ᶠ j in 𝓝[>] (d 2), Rb d b j ≠ Rc d j := by
    refine (ne_after (p := 1 - d 3) (q := β - 1) (Or.inr (Or.inr (by linarith)))).mono fun j h k => h ?_
    rw [eRb, Rc] at k; linear_combination k
  have gen : ∀ᶠ j in 𝓝[>] (d 2), ¬ (ht x j (R1 d b j) 3 = 0 ∧ ht x j (R1 d b j) 1 = ht x j (R1 d b j) 2) := by
    by_cases h : ∃ j, d 2 < j ∧ ht x j (R1 d b j) 3 = 0 ∧ ht x j (R1 d b j) 1 = ht x j (R1 d b j) 2
    · obtain ⟨i, hi, N, T⟩ := h
      exact (lt_wall hi).mono fun j hj k => once F S hj.ne k.1 N k.2 T
    · exact eventually_nhdsWithin_of_forall fun j (hj : d 2 < j) k => h ⟨j, hj, k⟩
  have all : ∀ᶠ j in 𝓝[>] (d 2), d 2 < j ∧ ht x j (RT x j) 5 < ht x j (RT x j) 3 ∧ R1 d b j ≠ Rb d b j ∧ R1 d b j ≠ Rc d j ∧
      Rb d b j ≠ R0 d b j ∧ Rb d b j ≠ Rc d j ∧ ¬ (ht x j (R1 d b j) 3 = 0 ∧ ht x j (R1 d b j) 1 = ht x j (R1 d b j) 2) ∧
      (ht x j (Rb d b j) 3 < ht x j (Rb d b j) 2 → ht x j (Rb d b j) 3 < ht x j (Rb d b j) 1 → 0 < ht x j (Rb d b j) 2 ∧ 0 < ht x j (Rb d b j) 4) :=
    Filter.Eventually.and self_mem_nhdsWithin ((tie_near tie).and (w1.and (w2.and (w3.and (w4.and (gen.and (near_Rb F S r gm)))))))
  obtain ⟨j, hj, t, k1, k2, k3, k4, k5, k6⟩ := all.exists
  rcases lt_or_gt_of_ne k1 with h | h
  · exact exit_R1 hS F S r hN hJ hj t h k2 k5
  · exact exit_Rb hS F S r hN hJ hj t h k3 k4 k6

/-- **The metric version.** -/
theorem isLocallyRupert_of_tie (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m)
    (c1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (c2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (c3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂)
    (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (h3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hJ : b₁₂ ≤ b₃₂)
    (tie : let y := (x 3 - x 0) - (x 2 - x 0)
      let z := (x 3 - x 0) - (x 1 - x 0)
      let v := (x 3 - x 0) - d₂ • y + ((d₂ * ⟪y, z⟫ - ⟪x 3 - x 0, z⟫) / ⟪z, z⟫) • z
      ⟪x 5 - x 0, v⟫ < ⟪x 3 - x 0, v⟫) : IsLocallyRupert (univ.image x) := by
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot c3
  by_contra hN
  exact isLocallyRupert_of_tie_frame hS F ⟨h1, h2, h3, h12, h13, h23⟩ hJ tie hN

theorem _root_.MinimalityExtra.tricappedWithCapBelowSlopeLocally : TricappedWithCapBelowSlopeLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h1 h2 h3 h12 h13 h23 slope
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot c3
  by_contra hN
  have S : Shape d b := ⟨h1, h2, h3, h12, h13, h23⟩
  have r := rows F hS.injective hN S
  -- `b₁₂ < b₃₂`
  have hJ : b 1 2 ≤ b 3 2 := by
    have d2 := F.T.cj.d0
    have B23 := F.T.cj.b1
    have B32 := F.T.ck.b1
    have s0 : 0 < b 2 1 + b 2 3 - d 2 := by linarith [r.b21]
    have m1 : d 2 < b 2 3 * b 3 2 := by
      have := mul_le_mul_of_nonneg_left h3 d2.le
      linarith [F.T.jk]
    have m2 : b 2 3 ≤ b 2 1 + b 2 3 - d 2 := by linarith [r.b21]
    refine le_of_lt (lt_of_mul_lt_mul_right (a := b 2 1 + b 2 3 - d 2) ?_ s0.le)
    have := mul_le_mul_of_nonneg_right m2 B32.le
    linarith
  exact isLocallyRupert_of_tie_frame hS F S hJ (tie_of_slope F S r slope (gM hS F S hN)) hN

/-! ### An example -/

/-- The example of the statement. -/
noncomputable def exS : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[3 / 8, 5 / 8, -1 / 8], !₂[-1, 1 / 2, 1 / 2], !₂[10 / 11, -4 / 11, 1 / 11]]

theorem exS_solid : Solid exS := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exS j⟫ = ⟪!₂[a, c, e], exS i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exS j⟫ <
      ⟪!₂[a, c, e], exS i⟫)) →
      ∃ m, IsOuterNormal exS t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-5) ?_
  on_goal 2 => refine key _ 0 (-1) (-4) ?_
  on_goal 3 => refine key _ (-1) 0 (-3) ?_
  on_goal 4 => refine key _ (-1) 0 (-2) ?_
  on_goal 5 => refine key _ (-1) (-2) 0 ?_
  on_goal 6 => refine key _ (-2) (-5) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 0 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exS, inner3] <;> norm_num)

/-- The hypotheses of `TricappedWithCapBelowSlopeLocally` can be satisfied. -/
theorem exS_isLocallyRupert : IsLocallyRupert (univ.image exS) := by
  have c : IsCapWithNumbers exS 1 2 3 5 1 (1 / 2) (1 / 2) ∧ IsCapWithNumbers exS 2 1 3 6 1 (5 / 2) (1 / 4) ∧ IsCapWithNumbers exS 3 1 2 4 1 3 5 := by
    refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exS]
  exact tricappedWithCapBelowSlopeLocally exS _ _ _ _ _ _ _ _ _ exS_solid c.1 c.2.1 c.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Minimality.TricappedSweep
