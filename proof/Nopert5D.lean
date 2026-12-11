module

public import NopertND

/-!
# The Rupert property for 5-simplices (INCOMPLETE: one `sorry`, PROBABLY FALSE)

Original goal: every solid convex polytope in ℝ⁵ with 6 vertices (a 5-simplex)
is Rupert.

`isRupert_of_inward` (`NopertND.lean`) reduces this to finding a view with a
strictly inward infinitesimal motion, but that appears not to exist for every
5-simplex, so `exists_inward_motion` below is probably false.

The suspected counterexample: two equilateral triangles of circumradius 1 in
orthogonal planes, a distance `h < 1/2` apart along the fifth axis. Floating
point sampling (not a proof) found no view with an inward motion. Whether this
simplex has a passage with a large rotation is open.

See `nopert229/simplex-dims/`.
-/

@[expose] public section

namespace Nopert5D

open scoped Matrix RealInnerProductSpace
open NopertND

local notation "E" k => EuclideanSpace ℝ (Fin k)

/-! ### The 5-simplex -/

/-- **The missing step.** Every 5-simplex has a view and an inward motion. -/
theorem exists_inward_motion (V : Finset (E 5)) (hcard : V.card = 6)
    (hsolid : (interior (convexHull ℝ (V : Set (E 5)))).Nonempty) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ, ∃ A : Matrix (Fin 5) (Fin 5) ℝ,
      Aᵀ = -A ∧ ∃ τ : E 4, InwardMotion (n := 4) V R A τ := by
  sorry

/-- Every 5-simplex is Rupert (modulo `exists_inward_motion`). -/
theorem isRupert_of_simplex5 (V : Finset (E 5)) (hcard : V.card = 6)
    (hsolid : (interior (convexHull ℝ (V : Set (E 5)))).Nonempty) :
    IsRupertND (n := 4) V := by
  obtain ⟨R, hR, A, hA, τ, h⟩ := exists_inward_motion V hcard hsolid
  exact isRupert_of_inward V R A hR hA τ h

/-! ### Exact Farkas obstruction at `R = 1` for $\Delta_h$ -/

private lemma linear_lt_of_mem_interior {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Set F} (f : F) (hf : f ≠ 0) (b : ℝ)
    (hbound : ∀ x ∈ S, ⟪f, x⟫ ≤ b) {p : F} (hp : p ∈ interior S) :
    ⟪f, p⟫ < b := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hmem : p + (r / (2 * ‖f‖)) • f ∈ S := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc r / (2 * ‖f‖) * ‖f‖ = r / 2 := by field_simp
      _ < r := by linarith
  have hle : ⟪f, p + (r / (2 * ‖f‖)) • f⟫ ≤ b := hbound _ hmem
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < r / (2 * ‖f‖) * ‖f‖ ^ 2 := by positivity
  linarith

/-- For any two unit-circumradius equilateral triangles in orthogonal 2D planes
separated by `h` along the fifth axis, `InwardMotion` is infeasible at `R = 1`. -/
theorem no_inward_motion_at_one
    (a b : Fin 3 → E 2)
    (ha_sum : a 0 + a 1 + a 2 = 0)
    (ha_norm : ∀ k, ⟪a k, a k⟫ = 1)
    (ha_dot : ∀ k k', k ≠ k' → ⟪a k, a k'⟫ = -(1 / 2 : ℝ))
    (hb_sum : b 0 + b 1 + b 2 = 0)
    (hb_norm : ∀ l, ⟪b l, b l⟫ = 1)
    (hb_dot : ∀ l l', l ≠ l' → ⟪b l, b l'⟫ = -(1 / 2 : ℝ))
    (h : ℝ) :
    let v1 : Fin 3 → E 5 := fun k => WithLp.toLp 2 ![a k 0, a k 1, 0, 0, -h / 2]
    let v2 : Fin 3 → E 5 := fun l => WithLp.toLp 2 ![0, 0, b l 0, b l 1, h / 2]
    let V : Finset (E 5) := (Finset.univ.image v1) ∪ (Finset.univ.image v2)
    ∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ = -A → ∀ τ : E 4,
      ¬ InwardMotion (n := 4) V 1 A τ := by
  classical
  intro v1 v2 V A hA τ hin
  -- Facet normals f_{k', l'} = (-2 a_{k'}, -2 b_{l'}) in E 4
  let fn : Fin 3 → Fin 3 → E 4 := fun k' l' =>
    WithLp.toLp 2 ![-2 * a k' 0, -2 * a k' 1, -2 * b l' 0, -2 * b l' 1]
  have hfn_ne : ∀ k' l', fn k' l' ≠ 0 := by
    intro k' l' h0
    have h4 : ⟪fn k' l', fn k' l'⟫ = 0 := by rw [h0, inner_zero_left]
    have hcalc : ⟪fn k' l', fn k' l'⟫ = 4 * ⟪a k', a k'⟫ + 4 * ⟪b l', b l'⟫ := by
      simp only [fn, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hcalc, ha_norm, hb_norm] at h4
    norm_num at h4
  have hproj_apply : ∀ (v : E 5) (i : Fin 4), proj (n := 4) v i = v i.castSucc := fun _ _ => rfl
  have hfn_v1 : ∀ k' l' k, ⟪fn k' l', proj (n := 4) (v1 k)⟫ = -2 * ⟪a k', a k⟫ := by
    intro k' l' k
    simp only [fn, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, hproj_apply,
      RCLike.inner_apply, conj_trivial]
    simp [v1]
    ring
  have hfn_v2 : ∀ k' l' l, ⟪fn k' l', proj (n := 4) (v2 l)⟫ = -2 * ⟪b l', b l⟫ := by
    intro k' l' l
    simp only [fn, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, hproj_apply,
      RCLike.inner_apply, conj_trivial]
    simp [v2]
    ring
  have hbound : ∀ k' l', ∀ x ∈ (fun p : E 5 => proj (n := 4) ((1 : Matrix (Fin 5) (Fin 5) ℝ).toEuclideanLin p)) ''
      convexHull ℝ (V : Set (E 5)), ⟪fn k' l', x⟫ ≤ 1 := by
    rintro k' l' x ⟨p, hp, rfl⟩
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec]
    change ⟪fn k' l', proj (n := 4) p⟫ ≤ 1
    have hmem : p ∈ {q : E 5 | ⟪fn k' l', proj (n := 4) q⟫ ≤ 1} := by
      refine convexHull_min (fun q hq => ?_) ?_ hp
      · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union,
          Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, V] at hq
        change ⟪fn k' l', proj (n := 4) q⟫ ≤ 1
        rcases hq with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · rw [hfn_v1]
          by_cases hk : k' = k
          · rw [hk, ha_norm]; norm_num
          · rw [ha_dot k' k hk]; norm_num
        · rw [hfn_v2]
          by_cases hl : l' = l
          · rw [hl, hb_norm]; norm_num
          · rw [hb_dot l' l hl]; norm_num
      · intro x hx y hy α β hα hβ hαβ
        change ⟪fn k' l', proj (n := 4) (α • x + β • y)⟫ ≤ 1
        simp only [Set.mem_ofPred_eq] at hx hy
        rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
        calc α * ⟪fn k' l', proj (n := 4) x⟫ + β * ⟪fn k' l', proj (n := 4) y⟫
            ≤ α * 1 + β * 1 := by gcongr
          _ = 1 := by linarith
    exact hmem
  have hlt : ∀ k k' l', k ≠ k' →
      ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < 0 := by
    intro k k' l' hkk'
    have hvk : v1 k ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨ε, hε, hmem⟩ := hin (v1 k) hvk
    have hlt1 := linear_lt_of_mem_interior (fn k' l') (hfn_ne k' l') 1 (hbound k' l') hmem
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp] at hlt1
    have hval : ⟪fn k' l', proj (n := 4) (v1 k)⟫ = 1 := by
      rw [hfn_v1, ha_dot k' k hkk'.symm]; norm_num
    rw [inner_add_right, real_inner_smul_right, hval] at hlt1
    change 1 + ε * ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < 1 at hlt1
    nlinarith
  -- Sum over all k ≠ k' and l' to get 0 < 0
  have hsum_neg : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
      ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < 0 := by
    have hinner : ∀ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
        ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < 0 := by
      intro k
      have hne : (Finset.univ.erase k).Nonempty := Finset.card_pos.mp (by simp)
      have hterm : ∀ k' ∈ Finset.univ.erase k,
          ∑ l' : Fin 3, ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < 0 := by
        intro k' hk'
        have hs : ∑ l' : Fin 3, ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ <
            ∑ _l' : Fin 3, (0 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 3))
            (fun l' _ => hlt k k' l' (Finset.mem_erase.mp hk').1.symm)
        simpa using hs
      have hs2 : ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
          ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ <
          ∑ _k' ∈ Finset.univ.erase k, (0 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne hterm
      simpa using hs2
    have hs3 : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
        ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ < ∑ _k : Fin 3, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 3)) (fun k _ => hinner k)
    simpa using hs3
  -- Now show the sum is 0
  have hsum_a : ∑ k : Fin 3, a k = 0 := by simpa [Fin.sum_univ_three, add_assoc] using ha_sum
  have hsum_b : ∑ l : Fin 3, b l = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hb_sum
  have hsum_fn_l : ∀ k', ∑ l' : Fin 3, fn k' l' =
      WithLp.toLp 2 ![-6 * a k' 0, -6 * a k' 1, 0, 0] := by
    intro k'
    have h0 := congrArg (fun x : E 2 => x 0) hsum_b
    have h1 := congrArg (fun x : E 2 => x 1) hsum_b
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply] at h0 h1
    ext i
    fin_cases i <;> simp [fn, Fin.sum_univ_three] <;> linarith
  have hsum_fn_all : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3, fn k' l' = 0 := by
    ext i
    have h0 := congrArg (fun x : E 2 => x 0) hsum_a
    have h1 := congrArg (fun x : E 2 => x 1) hsum_a
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply] at h0 h1
    fin_cases i <;> simp [hsum_fn_l, Fin.sum_univ_three] <;> linarith
  have htau0 : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3, ⟪fn k' l', τ⟫ = 0 := by
    simp only [← sum_inner, hsum_fn_all, inner_zero_left]
  -- Split v1 k = (a k, 0, 0) + (0, 0, -h/2)
  let va : Fin 3 → E 5 := fun k => WithLp.toLp 2 ![a k 0, a k 1, 0, 0, 0]
  let vh : E 5 := WithLp.toLp 2 ![0, 0, 0, 0, -h / 2]
  have hv1_eq : ∀ k, v1 k = va k + vh := fun k => by
    ext i; fin_cases i <;> simp [v1, va, vh]
  have hvh0 : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
      ⟪fn k' l', proj (n := 4) (A.toEuclideanLin vh)⟫ = 0 := by
    simp only [← sum_inner, hsum_fn_all, inner_zero_left]
  have hva_pair : ∀ k k', ⟪WithLp.toLp 2 ![-6 * a k' 0, -6 * a k' 1, 0, 0],
      proj (n := 4) (A.toEuclideanLin (va k))⟫ = -6 * ⟪va k', A.toEuclideanLin (va k)⟫ := by
    intro k k'
    simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_five, hproj_apply,
      RCLike.inner_apply, conj_trivial]
    simp [va]
    ring
  have hskew : ∀ x y : E 5, ⟪x, A.toEuclideanLin y⟫ + ⟪y, A.toEuclideanLin x⟫ = 0 := by
    intro x y
    have h1 : ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    have h2 : ⟪y, A.toEuclideanLin x⟫ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
      simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    ring
  have hva0 : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
      ⟪fn k' l', proj (n := 4) (A.toEuclideanLin (va k))⟫ = 0 := by
    have hsum_l : ∀ k k', ∑ l' : Fin 3, ⟪fn k' l', proj (n := 4) (A.toEuclideanLin (va k))⟫ =
        -6 * ⟪va k', A.toEuclideanLin (va k)⟫ := by
      intro k k'
      rw [← sum_inner, hsum_fn_l, hva_pair]
    simp only [hsum_l, ← Finset.mul_sum]
    have hpair_sum : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ⟪va k', A.toEuclideanLin (va k)⟫ = 0 := by
      simp only [Fin.sum_univ_three, Finset.sum_erase_eq_sub, Finset.mem_univ]
      have h01 := hskew (va 0) (va 1)
      have h02 := hskew (va 0) (va 2)
      have h12 := hskew (va 1) (va 2)
      have h00 := hskew (va 0) (va 0)
      have h11 := hskew (va 1) (va 1)
      have h22 := hskew (va 2) (va 2)
      linarith
    rw [hpair_sum, mul_zero]
  have hsum_zero : ∑ k : Fin 3, ∑ k' ∈ Finset.univ.erase k, ∑ l' : Fin 3,
      ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ = 0 := by
    have hsplit : ∀ k k' l', ⟪fn k' l', τ + proj (n := 4) (A.toEuclideanLin (v1 k))⟫ =
        ⟪fn k' l', τ⟫ + ⟪fn k' l', proj (n := 4) (A.toEuclideanLin (va k))⟫ +
        ⟪fn k' l', proj (n := 4) (A.toEuclideanLin vh)⟫ := by
      intro k k' l'
      simp only [hv1_eq, map_add, inner_add_right]
      ring
    simp only [hsplit, Finset.sum_add_distrib, htau0, hva0, hvh0, add_zero]
  linarith

/-! ### Sweeping lemmas for a cover-based 5D Nopert verification -/

/-- If a linear functional `⟪f, ·⟫` is bounded by `b` on all projected vertices
of `V`, it is bounded by `b` on the entire projected convex hull. -/
theorem linear_le_projected_hull {m : ℕ} (V : Finset (E (m + 1)))
    (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (f : E m) (b : ℝ)
    (hV : ∀ w ∈ V, ⟪f, proj (n := m) (R.toEuclideanLin w)⟫ ≤ b) :
    ∀ x ∈ {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
      proj (n := m) (R.toEuclideanLin p) = x}, ⟪f, x⟫ ≤ b := by
  rintro x ⟨p, hp, rfl⟩
  change p ∈ {q : E (m + 1) | ⟪f, proj (n := m) (R.toEuclideanLin q)⟫ ≤ b}
  refine convexHull_min (fun q hq => hV q hq) ?_ hp
  intro x hx y hy α β hα hβ hαβ
  change ⟪f, proj (n := m) (R.toEuclideanLin (α • x + β • y))⟫ ≤ b
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc α * ⟪f, proj (n := m) (R.toEuclideanLin x)⟫ +
        β * ⟪f, proj (n := m) (R.toEuclideanLin y)⟫
      ≤ α * b + β * b := by gcongr
    _ = b := by rw [← add_mul, hαβ, one_mul]

/-- **Sweeping Lemma 1 (Width obstruction):** If `(R_in, offset, R_out)` is a
Rupert passage for `V`, then along any nonzero direction `η`, the projected
width of `R_in` between any two vertices is strictly less than any outer
bound `M_max - M_min`. -/
theorem width_lt_of_passage {m : ℕ} (V : Finset (E (m + 1)))
    (R_in R_out : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (offset : E m)
    (hpass : {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        offset + proj (n := m) (R_in.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        proj (n := m) (R_out.toEuclideanLin p) = x})
    (η : E m) (hη : η ≠ 0) (M_min M_max : ℝ)
    (houter : ∀ w ∈ V, M_min ≤ ⟪η, proj (n := m) (R_out.toEuclideanLin w)⟫ ∧
      ⟪η, proj (n := m) (R_out.toEuclideanLin w)⟫ ≤ M_max) :
    ∀ v1 ∈ V, ∀ v2 ∈ V,
      ⟪η, proj (n := m) (R_in.toEuclideanLin (v1 - v2))⟫ < M_max - M_min := by
  intro v1 hv1 v2 hv2
  have hin1 : offset + proj (n := m) (R_in.toEuclideanLin v1) ∈
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        proj (n := m) (R_out.toEuclideanLin p) = x} :=
    hpass ⟨v1, subset_convexHull ℝ _ hv1, rfl⟩
  have hin2 : offset + proj (n := m) (R_in.toEuclideanLin v2) ∈
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        proj (n := m) (R_out.toEuclideanLin p) = x} :=
    hpass ⟨v2, subset_convexHull ℝ _ hv2, rfl⟩
  have hmax := linear_lt_of_mem_interior η hη M_max
    (linear_le_projected_hull V R_out η M_max fun w hw => (houter w hw).2) hin1
  have hmin := linear_lt_of_mem_interior (-η) (neg_ne_zero.mpr hη) (-M_min)
    (linear_le_projected_hull V R_out (-η) (-M_min) fun w hw => by
      rw [inner_neg_left]; linarith [(houter w hw).1]) hin2
  rw [inner_neg_left] at hmin
  rw [map_sub, map_sub, inner_sub_right]
  rw [inner_add_right] at hmax hmin
  linarith

/-- **Sweeping Lemma 2 (Side-view thickness bound for $\Delta_h$):**
For any `R_out ∈ SO(5)` and `η = proj (R_out e5)`, the outer shadow of $\Delta_h$
along `η` is bounded in `[-B, B]` where `B = |h|/2 + |R_out e5 4| * R_max`,
whenever every vertex `w ∈ V` satisfies `|w 4| ≤ |h|/2` and `‖w‖ ≤ R_max`. -/
theorem side_view_outer_bound (V : Finset (E 5))
    (R_out : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : R_out ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ)
    (h R_max : ℝ)
    (hV5 : ∀ w ∈ V, |w 4| ≤ |h| / 2)
    (hVnrm : ∀ w ∈ V, ‖w‖ ≤ R_max) :
    let e5 : E 5 := WithLp.toLp 2 ![0, 0, 0, 0, 1]
    let η : E 4 := proj (n := 4) (R_out.toEuclideanLin e5)
    let u5 : ℝ := R_out.toEuclideanLin e5 4
    ∀ w ∈ V, -( |h| / 2 + |u5| * R_max ) ≤ ⟪η, proj (n := 4) (R_out.toEuclideanLin w)⟫ ∧
      ⟪η, proj (n := 4) (R_out.toEuclideanLin w)⟫ ≤ |h| / 2 + |u5| * R_max := by
  intro e5 η u5 w hw
  have hproj_apply : ∀ (v : E 5) (i : Fin 4), proj (n := 4) v i = v i.castSucc := fun _ _ => rfl
  have hproj_inner : ∀ x y : E 5,
      ⟪proj (n := 4) x, proj (n := 4) y⟫ = ⟪x, y⟫ - x 4 * y 4 := by
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_four, hproj_apply,
      RCLike.inner_apply, conj_trivial, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 4).castSucc = 2 from rfl, show (3 : Fin 4).castSucc = 3 from rfl]
    ring
  have hR_orth : R_outᵀ * R_out = 1 := by
    have h1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
    rw [Matrix.mem_orthogonalGroup_iff] at h1
    exact mul_eq_one_comm.mp h1
  have hinner_pres : ∀ x y : E 5, ⟪R_out.toEuclideanLin x, R_out.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    have h1 : ⟪R_out.toEuclideanLin x, R_out.toEuclideanLin y⟫ =
        (R_out *ᵥ x.ofLp) ⬝ᵥ (R_out *ᵥ y.ofLp) := by
      simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    have h2 : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [h1, h2]
    calc (R_out *ᵥ x.ofLp) ⬝ᵥ (R_out *ᵥ y.ofLp)
        = ((R_out *ᵥ x.ofLp) ᵥ* R_out) ⬝ᵥ y.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (R_outᵀ *ᵥ (R_out *ᵥ x.ofLp)) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_transpose]
      _ = ((R_outᵀ * R_out) *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ y.ofLp := by rw [hR_orth, Matrix.one_mulVec]
  have he5w : ⟪e5, w⟫ = w 4 := by
    simp only [e5, PiLp.inner_apply, Fin.sum_univ_five, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hRw_nrm : |R_out.toEuclideanLin w 4| ≤ R_max := by
    have h1 : |R_out.toEuclideanLin w 4| ≤ ‖R_out.toEuclideanLin w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R_out.toEuclideanLin w) 4
    have h2 : ‖R_out.toEuclideanLin w‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hinner_pres]
    linarith [hVnrm w hw]
  have hval : ⟪η, proj (n := 4) (R_out.toEuclideanLin w)⟫ =
      w 4 - u5 * R_out.toEuclideanLin w 4 := by
    dsimp only [η, u5]
    rw [hproj_inner, hinner_pres, he5w]
  rw [hval]
  have h1 : |w 4| ≤ |h| / 2 := hV5 w hw
  have h2 : |u5 * R_out.toEuclideanLin w 4| ≤ |u5| * R_max := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hRw_nrm (abs_nonneg _)
  obtain ⟨ha, hb⟩ := abs_le.mp h1
  obtain ⟨hc, hd⟩ := abs_le.mp h2
  constructor <;> linarith

/-- **Sweeping Lemma 3 (Dual LP / Farkas certificate for `IsRupertND`):**
For any pose `(R_in, R_out)`, a nonnegative dual combination of active
`(facet, vertex)` constraints with `∑ λ_i • f_i = 0` and nonpositive
weighted slack rules out *every* translation `offset : E m`. -/
theorem not_passage_of_dual_certificate {m : ℕ} {ι : Type*} (s : Finset ι)
    (V : Finset (E (m + 1)))
    (R_in R_out : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : ι → E m) (b : ι → ℝ) (v : ι → E (m + 1)) (lam : ι → ℝ)
    (hlam_nn : ∀ i ∈ s, 0 ≤ lam i)
    (hlam_pos : ∃ i ∈ s, 0 < lam i)
    (hf_ne : ∀ i ∈ s, f i ≠ 0)
    (hv : ∀ i ∈ s, v i ∈ V)
    (hbound : ∀ i ∈ s, ∀ w ∈ V, ⟪f i, proj (n := m) (R_out.toEuclideanLin w)⟫ ≤ b i)
    (hbal : ∑ i ∈ s, lam i • f i = 0)
    (hslack : ∑ i ∈ s, lam i * (b i - ⟪f i, proj (n := m) (R_in.toEuclideanLin (v i))⟫) ≤ 0) :
    ∀ offset : E m, ¬ ({x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        offset + proj (n := m) (R_in.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (V : Set (E (m + 1))),
        proj (n := m) (R_out.toEuclideanLin p) = x}) := by
  intro offset hpass
  have hlt : ∀ i ∈ s, ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫ < b i := by
    intro i hi
    have hmem := hpass ⟨v i, subset_convexHull ℝ _ (hv i hi), rfl⟩
    exact linear_lt_of_mem_interior (f i) (hf_ne i hi) (b i)
      (linear_le_projected_hull V R_out (f i) (b i) (hbound i hi)) hmem
  have hpos_term : ∀ i ∈ s,
      0 ≤ lam i * (b i - ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫) := by
    intro i hi
    exact mul_nonneg (hlam_nn i hi) (by linarith [hlt i hi])
  obtain ⟨i0, hi0, hlam0⟩ := hlam_pos
  have hstrict : 0 < lam i0 * (b i0 - ⟪f i0, offset + proj (n := m) (R_in.toEuclideanLin (v i0))⟫) :=
    mul_pos hlam0 (by linarith [hlt i0 hi0])
  have hsum_pos : 0 < ∑ i ∈ s,
      lam i * (b i - ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫) := by
    calc 0 < lam i0 * (b i0 - ⟪f i0, offset + proj (n := m) (R_in.toEuclideanLin (v i0))⟫) := hstrict
      _ ≤ ∑ i ∈ s, lam i * (b i - ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫) :=
        Finset.single_le_sum hpos_term hi0
  have hoffset : ∑ i ∈ s, lam i * ⟪f i, offset⟫ = 0 := by
    have h : ⟪∑ i ∈ s, lam i • f i, offset⟫ = 0 := by rw [hbal, inner_zero_left]
    simpa only [sum_inner, real_inner_smul_left] using h
  have hrew : ∑ i ∈ s, lam i * (b i - ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫) =
      ∑ i ∈ s, lam i * (b i - ⟪f i, proj (n := m) (R_in.toEuclideanLin (v i))⟫) := by
    have hterm : ∀ i ∈ s,
        lam i * (b i - ⟪f i, offset + proj (n := m) (R_in.toEuclideanLin (v i))⟫) =
        lam i * (b i - ⟪f i, proj (n := m) (R_in.toEuclideanLin (v i))⟫) -
        lam i * ⟪f i, offset⟫ := by
      intro i _
      rw [inner_add_right]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hoffset, sub_zero]
  linarith

end Nopert5D
