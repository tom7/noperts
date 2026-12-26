module

public import MinimalityExtra.ContactMirror

/-!
# Passages with three contacts that agree only on the screen

A copy of the solid `V` is seen strictly inside the shadow of `V`, except for some contact points. In `MinimalityExtra.ContactPassage` each contact point of the copy is itself a point of the solid. Here the
two points only have the same place on the screen; their depths can be different.

- `isRupert_of_motion_and_tilt`: move the copy a little and tilt the view a little, both to first order.
- `isRupert_of_contacts_along_view`: three contacts whose depths are independent, for a copy `g V` and one view.
- `isRupert_of_screen_contacts`: the same with two views `u`, `w` and two triangles with congruent shadows. No planar motion is needed in the statement.
- `isRupert_of_screen_contacts_image`: the solid is compared with its image under an isometry `T` of space.
- `coneView`, `isRupert_of_coneView`: the second view as a formula.
- `Example.isRupert_generic`: a solid with the faces of the Septopert and 21 different distances, close to the family of the Septopert.
- `isRupert_of_two_fixed`, `isRupert_of_swapped_pair`: two points `F₀`, `F₁` stay and `P` takes the place of `Q`; or `F` stays and `P`, `Q` are exchanged.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.ContactScreen

open ContactPassage

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

local macro "vcoords" : tactic => `(tactic| (
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords))

section General

variable {V : Finset ℝ³} {u w : ℝ³}

/-! ## Moving the copy and tilting the view -/

/-- An orthogonal matrix is an isometry. -/
theorem isometry_of_orthogonal {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Isometry C.toEuclideanLin := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x => ?_
  have h1 : C.toEuclideanLin x ⬝ᵥ C.toEuclideanLin x = x ⬝ᵥ x := by
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_iff' hC, Matrix.one_mulVec]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact h1

/-- **A motion and a tilt of the view open the contacts.** The copy moves by `y ↦ y + (ω × y + τ)`, and the view `u` moves by `η`. A contact point `g x` is seen at the same place as the point
`g x + t u` of the solid. For `η = 0` and `t = 0` this is `isRupert_of_motion`. -/
theorem isRupert_of_motion_and_tilt {g : ℝ³ → ℝ³} (hg : Isometry g) (hu : u ≠ 0) {ω τ η : ℝ³}
    (h : ∀ x ∈ V, Under V u (g x) ∨ ∃ t : ℝ, g x + t • u ∈ convexHull ℝ (V : Set ℝ³) ∧ Under V u (g x + (cross ω (g x) + τ + t • η))) :
    IsRupert V := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun ε : ℝ => u + ε • η) (𝓝[>] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add (h0.smul_const η)
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, Under V (u + ε • η) (g x + ε • (SymOpen.turn ω ε (g x) + τ)) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    have ht : Tendsto (fun ε : ℝ => SymOpen.turn ω ε (g x)) (𝓝[>] 0) (𝓝 (cross ω (g x))) := by
      have := (Continuous.turn ω continuous_id (continuous_const (y := g x))).tendsto (0 : ℝ)
      simp only [id, SymOpen.turn_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    rcases h x hx with h | ⟨t, h1, h2⟩
    · refine h.eventually hv ?_
      simpa using (tendsto_const_nhds (x := g x)).add (h0.smul (ht.add_const τ))
    · have h2' : Under V u (g x + t • u + (cross ω (g x) + τ + t • η)) := by
        refine Under.shift (r := -t) ?_
        convert h2 using 1
        module
      filter_upwards [h2'.eventually hv (tendsto_const_nhds.add ((ht.add_const τ).add_const (t • η))), Ioo_mem_nhdsGT one_pos] with ε h3 h4
      refine Under.shift (r := t) ?_
      have := h3.combo h1 h4.1 h4.2.le
      convert this using 1
      module
  obtain ⟨ε, hε, hne⟩ := (key.and (hv.eventually_ne hu)).exists
  obtain ⟨C, hC, hCz⟩ := SymOpen.exists_turn ω ε
  refine isRupert_of_under (g := fun x => C.toEuclideanLin (g x) + ε • τ) ((isometry_add_right _).comp ((isometry_of_orthogonal hC).comp hg)) hne
    fun x hx => ?_
  have := hε x hx
  rwa [smul_add, ← add_assoc, ← hCz] at this

/-- Points of the copy that a motion and a tilt of the view move strictly inside form a convex set. -/
theorem convex_opened_tilt (V : Finset ℝ³) (u ω τ η : ℝ³) :
    Convex ℝ {y | ∃ t : ℝ, y + t • u ∈ convexHull ℝ (V : Set ℝ³) ∧ Under V u (y + (cross ω y + τ + t • η))} := by
  rintro x ⟨s, hs, hs'⟩ y ⟨t, ht, ht'⟩ a b ha hb hab
  refine ⟨a * s + b * t, ?_, ?_⟩
  · have := convex_convexHull ℝ (V : Set ℝ³) hs ht ha hb hab
    convert this using 1
    module
  · have := convex_under V u hs' ht' ha hb hab
    simp only [Set.mem_ofPred_eq] at this
    convert this using 1
    have e : cross ω (a • x + b • y) = a • cross ω x + b • cross ω y := by vcoords
    rw [e]
    linear_combination (norm := module) (-hab) • τ

/-- Three vector equations with the rows `(k i, 1, t i)`. -/
theorem exists_solution (k₀ k₁ k₂ t₀ t₁ t₂ : ℝ) (hD : (k₁ - k₀) * (t₂ - t₀) - (k₂ - k₀) * (t₁ - t₀) ≠ 0) (d₀ d₁ d₂ : ℝ³) :
    ∃ ξ τ η : ℝ³, k₀ • ξ + τ + t₀ • η = d₀ ∧ k₁ • ξ + τ + t₁ • η = d₁ ∧ k₂ • ξ + τ + t₂ • η = d₂ := by
  obtain ⟨c, hc⟩ : ∃ c, c * ((k₁ - k₀) * (t₂ - t₀) - (k₂ - k₀) * (t₁ - t₀)) = 1 := ⟨_, inv_mul_cancel₀ hD⟩
  refine ⟨c • ((t₂ - t₀) • (d₁ - d₀) - (t₁ - t₀) • (d₂ - d₀)),
    d₀ - k₀ • (c • ((t₂ - t₀) • (d₁ - d₀) - (t₁ - t₀) • (d₂ - d₀))) - t₀ • (c • ((k₁ - k₀) • (d₂ - d₀) - (k₂ - k₀) • (d₁ - d₀))),
    c • ((k₁ - k₀) • (d₂ - d₀) - (k₂ - k₀) • (d₁ - d₀)), ?_, ?_, ?_⟩
  · module
  · linear_combination (norm := module) hc • (d₁ - d₀)
  · linear_combination (norm := module) hc • (d₂ - d₀)

/-- **Three contacts along the view.** The points `y₀`, `y₁`, `y₂` of the copy are seen along `u` at the places of the points `y i + t i u` of the solid. The depths `⟪u, y i⟫` and the
differences of depth `t i` are independent. All other points of the copy are strictly inside, or in the triangle `y₀ y₁ y₂`. -/
theorem isRupert_of_contacts_along_view {g : ℝ³ → ℝ³} (hg : Isometry g) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {y₀ y₁ y₂ : ℝ³} {t₀ t₁ t₂ : ℝ} (h₀ : y₀ + t₀ • u ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : y₁ + t₁ • u ∈ convexHull ℝ (V : Set ℝ³))
    (h₂ : y₂ + t₂ • u ∈ convexHull ℝ (V : Set ℝ³)) (hD : ⟪u, y₁ - y₀⟫ * (t₂ - t₀) ≠ ⟪u, y₂ - y₀⟫ * (t₁ - t₀))
    (h : ∀ x ∈ V, g x ∈ convexHull ℝ {y₀, y₁, y₂} ∨ Under V u (g x)) : IsRupert V := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hD
  obtain ⟨z, hz⟩ := hV
  obtain ⟨ξ, τ, η, e₀, e₁, e₂⟩ := exists_solution ⟪u, y₀⟫ ⟪u, y₁⟫ ⟪u, y₂⟫ t₀ t₁ t₂ (by rwa [← inner_sub_right, ← inner_sub_right, sub_ne_zero])
    (z - (y₀ + t₀ • u)) (z - (y₁ + t₁ • u)) (z - (y₂ + t₂ • u))
  have hc : ∀ y, cross (cross u ξ) y = ⟪u, y⟫ • ξ - ⟪ξ, y⟫ • u := fun y => by vcoords
  have open_of : ∀ (y : ℝ³) (t : ℝ), ⟪u, y⟫ • ξ + τ + t • η = z - (y + t • u) → Under V u (y + (cross (cross u ξ) y + τ + t • η)) := by
    intro y t e
    refine ⟨t + ⟪ξ, y⟫, ?_⟩
    convert hz using 1
    rw [hc]
    linear_combination (norm := module) e
  refine isRupert_of_motion_and_tilt hg hu (ω := cross u ξ) (τ := τ) (η := η) fun x hx => (h x hx).symm.imp_right fun hx => ?_
  refine convexHull_min ?_ (convex_opened_tilt V u _ τ η) hx
  rintro y (rfl | rfl | rfl)
  exacts [⟨t₀, h₀, open_of _ _ e₀⟩, ⟨t₁, h₁, open_of _ _ e₁⟩, ⟨t₂, h₂, open_of _ _ e₂⟩]

/-! ## Two views -/

/-- Vectors with the same inner products are related by a linear isometry of space. They can be dependent. -/
theorem exists_linearIsometry_of_inner {n : ℕ} {v v' : Fin n → ℝ³} (h : ∀ i j, ⟪v i, v j⟫ = ⟪v' i, v' j⟫) :
    ∃ L : ℝ³ →ₗᵢ[ℝ] ℝ³, ∀ i, L (v i) = v' i := by
  let A := Fintype.linearCombination ℝ v
  let B := Fintype.linearCombination ℝ v'
  have hAB : ∀ c, ‖B c‖ = ‖A c‖ := by
    intro c
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨r, hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hr' : ∀ s, A (r s) = s := fun s => congrArg Subtype.val (LinearMap.congr_fun hr s)
  let M : LinearMap.range A →ₗᵢ[ℝ] ℝ³ := ⟨B ∘ₗ r, fun s => by
    rw [LinearMap.comp_apply, hAB, hr']; rfl⟩
  refine ⟨M.extend, fun i => ?_⟩
  have hA : A (Pi.single i 1) = v i := by simp [A]
  have hB : B (Pi.single i 1) = v' i := by simp [B]
  have e : M.extend (v i) = M ⟨v i, _, hA⟩ := M.extend_apply ⟨v i, _, hA⟩
  rw [e, ← hB, ← sub_eq_zero, ← norm_eq_zero]
  change ‖B (r _) - B _‖ = 0
  rw [← map_sub, hAB, map_sub, hr', hA, sub_self, norm_zero]

/-- **Three contacts on the screen, for an image of the solid.** Compare the shadow of `V` along `u` with the shadow of `T V` along `w`, where `T` is any isometry of space, and `u`, `w` have the same length.
See `isRupert_of_screen_contacts`. -/
theorem isRupert_of_screen_contacts_image {T : ℝ³ → ℝ³} (hT : Isometry T) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hw : ⟪w, w⟫ = ⟪u, u⟫) {c₀ c₁ c₂ s₀ s₁ s₂ : ℝ³} (h₀ : c₀ ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : c₁ ∈ convexHull ℝ (V : Set ℝ³))
    (h₂ : c₂ ∈ convexHull ℝ (V : Set ℝ³))
    (h11 : ⟪u, u⟫ * ⟪c₁ - c₀, c₁ - c₀⟫ - ⟪u, c₁ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₁ - s₀, s₁ - s₀⟫ - ⟪w, s₁ - s₀⟫ ^ 2)
    (h12 : ⟪u, u⟫ * ⟪c₁ - c₀, c₂ - c₀⟫ - ⟪u, c₁ - c₀⟫ * ⟪u, c₂ - c₀⟫ = ⟪u, u⟫ * ⟪s₁ - s₀, s₂ - s₀⟫ - ⟪w, s₁ - s₀⟫ * ⟪w, s₂ - s₀⟫)
    (h22 : ⟪u, u⟫ * ⟪c₂ - c₀, c₂ - c₀⟫ - ⟪u, c₂ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₂ - s₀, s₂ - s₀⟫ - ⟪w, s₂ - s₀⟫ ^ 2)
    (hD : ⟪u, c₁ - c₀⟫ * ⟪w, s₂ - s₀⟫ ≠ ⟪u, c₂ - c₀⟫ * ⟪w, s₁ - s₀⟫)
    (h : ∀ x ∈ V, T x ∈ convexHull ℝ {s₀, s₁, s₂} ∨
      ∃ l m k : ℝ, T x = s₀ + l • (s₁ - s₀) + m • (s₂ - s₀) + k • w ∧ Under V u (c₀ + l • (c₁ - c₀) + m • (c₂ - c₀))) : IsRupert V := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hD
  set n := ⟪u, u⟫ with hn
  have hn0 : n ≠ 0 := inner_self_ne_zero.2 hu
  set e₁ := c₁ - c₀ with he₁
  set e₂ := c₂ - c₀ with he₂
  set f₁ := s₁ - s₀ with hf₁
  set f₂ := s₂ - s₀ with hf₂
  obtain ⟨L, hL⟩ := exists_linearIsometry_of_inner (v := ![w, n • f₁ - ⟪w, f₁⟫ • w, n • f₂ - ⟪w, f₂⟫ • w])
    (v' := ![u, n • e₁ - ⟪u, e₁⟫ • u, n • e₂ - ⟪u, e₂⟫ • u]) (by
      have c1 := real_inner_comm w f₁
      have c2 := real_inner_comm w f₂
      have c3 := real_inner_comm u e₁
      have c4 := real_inner_comm u e₂
      have c5 := real_inner_comm f₁ f₂
      have c6 := real_inner_comm e₁ e₂
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, hw, ← hn, c1, c2, c3, c4, c5, c6]
      · ring
      · ring
      · ring
      · linear_combination (-n) * h11
      · linear_combination (-n) * h12
      · ring
      · linear_combination (-n) * h12
      · linear_combination (-n) * h22)
  have L0 : L w = u := hL 0
  have L1 : L (n • f₁ - ⟪w, f₁⟫ • w) = n • e₁ - ⟪u, e₁⟫ • u := hL 1
  have L2 : L (n • f₂ - ⟪w, f₂⟫ • w) = n • e₂ - ⟪u, e₂⟫ • u := hL 2
  have solve : ∀ (e f : ℝ³) (a b : ℝ), L (n • f - b • w) = n • e - a • u → L f = e + (n⁻¹ * (b - a)) • u := by
    intro e f a b H
    rw [map_sub, map_smul, map_smul, L0] at H
    have hi : n⁻¹ * n = 1 := inv_mul_cancel₀ hn0
    linear_combination (norm := module) n⁻¹ • H + hi • (e - L f)
  have L1' := solve _ _ _ _ L1
  have L2' := solve _ _ _ _ L2
  set κ₁ := n⁻¹ * (⟪w, f₁⟫ - ⟪u, e₁⟫) with hκ₁
  set κ₂ := n⁻¹ * (⟪w, f₂⟫ - ⟪u, e₂⟫) with hκ₂
  have k1 : n * κ₁ = ⟪w, f₁⟫ - ⟪u, e₁⟫ := mul_inv_cancel_left₀ hn0 _
  have k2 : n * κ₂ = ⟪w, f₂⟫ - ⟪u, e₂⟫ := mul_inv_cancel_left₀ hn0 _
  refine isRupert_of_contacts_along_view (g := fun x => L (T x - s₀) + c₀) (u := u) (y₀ := c₀) (y₁ := c₁ + κ₁ • u) (y₂ := c₂ + κ₂ • u) (t₀ := 0) (t₁ := -κ₁)
    (t₂ := -κ₂) ((isometry_add_right c₀).comp (L.isometry.comp ((IsometryEquiv.subRight s₀).isometry.comp hT))) hV (by simpa using h₀) (by simpa using h₁)
    (by simpa using h₂) ?_ fun x hx => ?_
  · have i1 : ⟪u, c₁ + κ₁ • u - c₀⟫ = ⟪w, f₁⟫ := by
      rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, ← hn, ← he₁]; linarith
    have i2 : ⟪u, c₂ + κ₂ • u - c₀⟫ = ⟪w, f₂⟫ := by
      rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, ← hn, ← he₂]; linarith
    rw [i1, i2]
    intro H
    exact hD (by linear_combination -n * H - ⟪w, f₁⟫ * k2 + ⟪w, f₂⟫ * k1)
  · rcases h x hx with h | ⟨l, m, k, h, h'⟩
    · left
      have hc : Convex ℝ {p : ℝ³ | L (p - s₀) + c₀ ∈ convexHull ℝ {c₀, c₁ + κ₁ • u, c₂ + κ₂ • u}} := by
        intro p hp q hq a b ha hb hab
        have := convex_convexHull ℝ {c₀, c₁ + κ₁ • u, c₂ + κ₂ • u} hp hq ha hb hab
        rw [Set.mem_ofPred_eq]
        convert this using 1
        simp only [map_sub, map_add, map_smul]
        linear_combination (norm := module) hab • (L s₀ - c₀)
      refine convexHull_min ?_ hc h
      rintro p (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · refine subset_convexHull ℝ _ (.inr (.inl ?_))
        change L f₁ + c₀ = _
        rw [L1', he₁]; module
      · refine subset_convexHull ℝ _ (.inr (.inr ?_))
        change L f₂ + c₀ = _
        rw [L2', he₂]; module
    · right
      refine Under.shift (r := -(l * κ₁ + m * κ₂ + k)) ?_
      convert h' using 1
      have : T x - s₀ = l • f₁ + m • f₂ + k • w := by rw [h]; module
      rw [this, map_add, map_add, map_smul, map_smul, map_smul, L0, L1', L2']
      module

/-- **Three contacts on the screen.** Look at the solid along `u` and along `w`; the two vectors have the same length. The triangle `c₀ c₁ c₂` seen along `u` and the triangle `s₀ s₁ s₂` seen along `w` are congruent on the
screen (`h11`, `h12`, `h22`). The points `c i` are points of the solid. Move the second picture such that the two triangles agree; this can be a rotation or a reflection of the screen. Suppose that each vertex is in the triangle
`s₀ s₁ s₂`, or is strictly inside the shadow after the motion. (A point with the coordinates `l`, `m` in the second triangle goes to the point with the same coordinates in the first one.)
If the pairs of depths are not proportional (`hD`), then the solid is Rupert. -/
theorem isRupert_of_screen_contacts (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hw : ⟪w, w⟫ = ⟪u, u⟫) {c₀ c₁ c₂ s₀ s₁ s₂ : ℝ³} (h₀ : c₀ ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : c₁ ∈ convexHull ℝ (V : Set ℝ³))
    (h₂ : c₂ ∈ convexHull ℝ (V : Set ℝ³))
    (h11 : ⟪u, u⟫ * ⟪c₁ - c₀, c₁ - c₀⟫ - ⟪u, c₁ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₁ - s₀, s₁ - s₀⟫ - ⟪w, s₁ - s₀⟫ ^ 2)
    (h12 : ⟪u, u⟫ * ⟪c₁ - c₀, c₂ - c₀⟫ - ⟪u, c₁ - c₀⟫ * ⟪u, c₂ - c₀⟫ = ⟪u, u⟫ * ⟪s₁ - s₀, s₂ - s₀⟫ - ⟪w, s₁ - s₀⟫ * ⟪w, s₂ - s₀⟫)
    (h22 : ⟪u, u⟫ * ⟪c₂ - c₀, c₂ - c₀⟫ - ⟪u, c₂ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₂ - s₀, s₂ - s₀⟫ - ⟪w, s₂ - s₀⟫ ^ 2)
    (hD : ⟪u, c₁ - c₀⟫ * ⟪w, s₂ - s₀⟫ ≠ ⟪u, c₂ - c₀⟫ * ⟪w, s₁ - s₀⟫)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {s₀, s₁, s₂} ∨
      ∃ l m k : ℝ, x = s₀ + l • (s₁ - s₀) + m • (s₂ - s₀) + k • w ∧ Under V u (c₀ + l • (c₁ - c₀) + m • (c₂ - c₀))) : IsRupert V :=
  isRupert_of_screen_contacts_image isometry_id hV hw h₀ h₁ h₂ h11 h12 h22 hD h

/-! ## The second view as a formula -/

/-- The vector `w` with `⟪w, f₁⟫ = b₁`, `⟪w, f₂⟫ = b₂` and `⟪w, f₁ × f₂⟫ = δ`. -/
noncomputable def coneView (f₁ f₂ : ℝ³) (b₁ b₂ δ : ℝ) : ℝ³ :=
  ⟪cross f₁ f₂, cross f₁ f₂⟫⁻¹ • ((b₁ * ⟪f₂, f₂⟫ - b₂ * ⟪f₁, f₂⟫) • f₁ + (b₂ * ⟪f₁, f₁⟫ - b₁ * ⟪f₁, f₂⟫) • f₂ + δ • cross f₁ f₂)

theorem inner_coneView_left {f₁ f₂ : ℝ³} (hf : cross f₁ f₂ ≠ 0) (b₁ b₂ δ : ℝ) : ⟪coneView f₁ f₂ b₁ b₂ δ, f₁⟫ = b₁ := by
  have hD : ⟪cross f₁ f₂, cross f₁ f₂⟫ ≠ 0 := inner_self_ne_zero.2 hf
  rw [coneView, real_inner_smul_left, inv_mul_eq_iff_eq_mul₀ hD]
  coords

theorem inner_coneView_right {f₁ f₂ : ℝ³} (hf : cross f₁ f₂ ≠ 0) (b₁ b₂ δ : ℝ) : ⟪coneView f₁ f₂ b₁ b₂ δ, f₂⟫ = b₂ := by
  have hD : ⟪cross f₁ f₂, cross f₁ f₂⟫ ≠ 0 := inner_self_ne_zero.2 hf
  rw [coneView, real_inner_smul_left, inv_mul_eq_iff_eq_mul₀ hD]
  coords

theorem inner_coneView_self {f₁ f₂ : ℝ³} (hf : cross f₁ f₂ ≠ 0) (b₁ b₂ δ : ℝ) :
    ⟪coneView f₁ f₂ b₁ b₂ δ, coneView f₁ f₂ b₁ b₂ δ⟫ * ⟪cross f₁ f₂, cross f₁ f₂⟫ =
      b₁ ^ 2 * ⟪f₂, f₂⟫ - 2 * b₁ * b₂ * ⟪f₁, f₂⟫ + b₂ ^ 2 * ⟪f₁, f₁⟫ + δ ^ 2 := by
  have hD : ⟪cross f₁ f₂, cross f₁ f₂⟫ ≠ 0 := inner_self_ne_zero.2 hf
  rw [coneView, real_inner_smul_left, real_inner_smul_right]
  field_simp
  coords

/-- Each vector is given by its three products. -/
theorem eq_coneView {f₁ f₂ w : ℝ³} (hf : cross f₁ f₂ ≠ 0) : w = coneView f₁ f₂ ⟪w, f₁⟫ ⟪w, f₂⟫ ⟪w, cross f₁ f₂⟫ := by
  rw [coneView, eq_inv_smul_iff₀ (inner_self_ne_zero.2 hf)]
  vcoords

theorem gram_two (x y : ℝ³) : ⟪cross x y, cross x y⟫ = ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2 := by coords

theorem gram_three (x y z : ℝ³) : det3 x y z ^ 2 =
    ⟪z, z⟫ * (⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2) - (⟪z, x⟫ ^ 2 * ⟪y, y⟫ - 2 * ⟪z, x⟫ * ⟪z, y⟫ * ⟪x, y⟫ + ⟪z, y⟫ ^ 2 * ⟪x, x⟫) := by coords

/-- If `b₁`, `b₂` satisfy the three equations of congruence, then the second view is a rational function of the data: Take `δ = ± det (e₁, e₂, u)`. No square root and no further inequality is needed. -/
theorem coneView_length {e₁ e₂ f₁ f₂ : ℝ³} (hu : u ≠ 0) (hf : cross f₁ f₂ ≠ 0) {b₁ b₂ δ : ℝ} (hδ : δ ^ 2 = det3 e₁ e₂ u ^ 2)
    (h11 : ⟪u, u⟫ * ⟪e₁, e₁⟫ - ⟪u, e₁⟫ ^ 2 = ⟪u, u⟫ * ⟪f₁, f₁⟫ - b₁ ^ 2)
    (h12 : ⟪u, u⟫ * ⟪e₁, e₂⟫ - ⟪u, e₁⟫ * ⟪u, e₂⟫ = ⟪u, u⟫ * ⟪f₁, f₂⟫ - b₁ * b₂)
    (h22 : ⟪u, u⟫ * ⟪e₂, e₂⟫ - ⟪u, e₂⟫ ^ 2 = ⟪u, u⟫ * ⟪f₂, f₂⟫ - b₂ ^ 2) :
    ⟪coneView f₁ f₂ b₁ b₂ δ, coneView f₁ f₂ b₁ b₂ δ⟫ = ⟪u, u⟫ := by
  have hn : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
  refine mul_right_cancel₀ (inner_self_ne_zero (𝕜 := ℝ).2 hf) (mul_left_cancel₀ hn ?_)
  rw [inner_coneView_self hf, hδ, gram_three, gram_two]
  linear_combination (⟪u, u⟫ * ⟪e₂, e₂⟫ - ⟪u, e₂⟫ ^ 2) * h11 + (⟪u, u⟫ * ⟪f₁, f₁⟫ - b₁ ^ 2) * h22 -
    (⟪u, u⟫ * ⟪e₁, e₂⟫ - ⟪u, e₁⟫ * ⟪u, e₂⟫ + ⟪u, u⟫ * ⟪f₁, f₂⟫ - b₁ * b₂) * h12

/-- **Three contacts, with the second view as a formula.** The depths `b₁`, `b₂` solve the equations of congruence. -/
theorem isRupert_of_coneView (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {c₀ c₁ c₂ s₀ s₁ s₂ : ℝ³}
    (h₀ : c₀ ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : c₁ ∈ convexHull ℝ (V : Set ℝ³)) (h₂ : c₂ ∈ convexHull ℝ (V : Set ℝ³))
    (hs : cross (s₁ - s₀) (s₂ - s₀) ≠ 0) {b₁ b₂ δ : ℝ} (hδ : δ ^ 2 = det3 (c₁ - c₀) (c₂ - c₀) u ^ 2)
    (h11 : ⟪u, u⟫ * ⟪c₁ - c₀, c₁ - c₀⟫ - ⟪u, c₁ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₁ - s₀, s₁ - s₀⟫ - b₁ ^ 2)
    (h12 : ⟪u, u⟫ * ⟪c₁ - c₀, c₂ - c₀⟫ - ⟪u, c₁ - c₀⟫ * ⟪u, c₂ - c₀⟫ = ⟪u, u⟫ * ⟪s₁ - s₀, s₂ - s₀⟫ - b₁ * b₂)
    (h22 : ⟪u, u⟫ * ⟪c₂ - c₀, c₂ - c₀⟫ - ⟪u, c₂ - c₀⟫ ^ 2 = ⟪u, u⟫ * ⟪s₂ - s₀, s₂ - s₀⟫ - b₂ ^ 2)
    (hD : ⟪u, c₁ - c₀⟫ * b₂ ≠ ⟪u, c₂ - c₀⟫ * b₁)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {s₀, s₁, s₂} ∨ ∃ l m k : ℝ,
      x = s₀ + l • (s₁ - s₀) + m • (s₂ - s₀) + k • coneView (s₁ - s₀) (s₂ - s₀) b₁ b₂ δ ∧ Under V u (c₀ + l • (c₁ - c₀) + m • (c₂ - c₀))) :
    IsRupert V := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hD
  refine isRupert_of_screen_contacts hV (coneView_length hu hs hδ h11 h12 h22) h₀ h₁ h₂ ?_ ?_ ?_ ?_ h <;>
    simpa only [inner_coneView_left hs, inner_coneView_right hs]

/-- **Two fixed points, and `P` for `Q`.** The points `F₀`, `F₁` of the copy are seen at the places of `F₀`, `F₁`, and `Q` is seen at the place of `P`. The views `u` form a quadratic cone (`hcone`); put
`q = ⟪F₁ - F₀, P - Q⟫`. The second view has the same depth difference of `F₀` and `F₁` as `u`. -/
theorem isRupert_of_two_fixed (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {F₀ F₁ P Q : ℝ³}
    (h₀ : F₀ ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : F₁ ∈ convexHull ℝ (V : Set ℝ³)) (hP : P ∈ convexHull ℝ (V : Set ℝ³))
    (hs : cross (F₁ - F₀) (Q - F₀) ≠ 0) {q δ : ℝ} (hq : q = ⟪F₁ - F₀, P - F₀⟫ - ⟪F₁ - F₀, Q - F₀⟫) (hq0 : q ≠ 0) (hu : u ≠ 0)
    (hcone : q ^ 2 * ⟪u, u⟫ - 2 * q * ⟪u, F₁ - F₀⟫ * ⟪u, P - F₀⟫ + (⟪P - F₀, P - F₀⟫ - ⟪Q - F₀, Q - F₀⟫) * ⟪u, F₁ - F₀⟫ ^ 2 = 0)
    (hδ : δ ^ 2 = det3 (F₁ - F₀) (P - F₀) u ^ 2)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {F₀, F₁, Q} ∨ ∃ l m k : ℝ,
      x = F₀ + l • (F₁ - F₀) + m • (Q - F₀) +
        k • coneView (F₁ - F₀) (Q - F₀) ⟪u, F₁ - F₀⟫ (⟪u, P - F₀⟫ - q * ⟪u, u⟫ / ⟪u, F₁ - F₀⟫) δ ∧
      Under V u (F₀ + l • (F₁ - F₀) + m • (P - F₀))) : IsRupert V := by
  have hn : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
  have ha : ⟪u, F₁ - F₀⟫ ≠ 0 := by
    intro ha
    rw [ha] at hcone
    exact mul_ne_zero (pow_ne_zero 2 hq0) hn (by linarith)
  have hd : q * ⟪u, u⟫ / ⟪u, F₁ - F₀⟫ * ⟪u, F₁ - F₀⟫ = q * ⟪u, u⟫ := div_mul_cancel₀ _ ha
  set d := q * ⟪u, u⟫ / ⟪u, F₁ - F₀⟫
  refine isRupert_of_coneView hV h₀ h₁ hP hs hδ rfl ?_ ?_ ?_ h
  · linear_combination -⟪u, u⟫ * hq - hd
  · refine mul_right_cancel₀ (pow_ne_zero 2 ha) ?_
    linear_combination ⟪u, u⟫ * hcone + (d * ⟪u, F₁ - F₀⟫ + q * ⟪u, u⟫ - 2 * ⟪u, P - F₀⟫ * ⟪u, F₁ - F₀⟫) * hd
  · intro H
    exact mul_ne_zero hq0 hn (by linear_combination -H - hd)

/-- **One fixed point, and `P`, `Q` exchanged.** The view `u` is on the cone where `F P` and `F Q` have the same length on the screen (`hcone`), but not in space. The second view `w` has the same depths of `P` and `Q`
relative to `F` as `u`: it is `u` itself, or its mirror image in the plane `F P Q` (`isRupert_of_swapped_pair_self`, `isRupert_of_swapped_pair_mirror`). -/
theorem isRupert_of_swapped_pair (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {F P Q : ℝ³}
    (hF : F ∈ convexHull ℝ (V : Set ℝ³)) (hP : P ∈ convexHull ℝ (V : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (V : Set ℝ³)) (hu : u ≠ 0)
    (hne : ⟪P - F, P - F⟫ ≠ ⟪Q - F, Q - F⟫)
    (hcone : ⟪u, u⟫ * (⟪P - F, P - F⟫ - ⟪Q - F, Q - F⟫) = ⟪u, P - F⟫ ^ 2 - ⟪u, Q - F⟫ ^ 2)
    (hw : ⟪w, w⟫ = ⟪u, u⟫) (hwP : ⟪w, P - F⟫ = ⟪u, P - F⟫) (hwQ : ⟪w, Q - F⟫ = ⟪u, Q - F⟫)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {F, Q, P} ∨ ∃ l m k : ℝ,
      x = F + l • (Q - F) + m • (P - F) + k • w ∧ Under V u (F + l • (P - F) + m • (Q - F))) : IsRupert V := by
  refine isRupert_of_screen_contacts hV hw hF hP hQ ?_ ?_ ?_ ?_ h
  · rw [hwQ]; linear_combination hcone
  · rw [hwQ, hwP, real_inner_comm (P - F) (Q - F)]; ring
  · rw [hwP]; linear_combination -hcone
  · rw [hwQ, hwP]
    intro H
    exact mul_ne_zero (inner_self_ne_zero (𝕜 := ℝ).2 hu) (sub_ne_zero.2 hne) (by linear_combination hcone + H)

theorem isRupert_of_swapped_pair_self (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {F P Q : ℝ³}
    (hF : F ∈ convexHull ℝ (V : Set ℝ³)) (hP : P ∈ convexHull ℝ (V : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (V : Set ℝ³)) (hu : u ≠ 0)
    (hne : ⟪P - F, P - F⟫ ≠ ⟪Q - F, Q - F⟫)
    (hcone : ⟪u, u⟫ * (⟪P - F, P - F⟫ - ⟪Q - F, Q - F⟫) = ⟪u, P - F⟫ ^ 2 - ⟪u, Q - F⟫ ^ 2)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {F, Q, P} ∨ ∃ l m k : ℝ,
      x = F + l • (Q - F) + m • (P - F) + k • u ∧ Under V u (F + l • (P - F) + m • (Q - F))) : IsRupert V :=
  isRupert_of_swapped_pair hV hF hP hQ hu hne hcone rfl rfl rfl h

theorem isRupert_of_swapped_pair_mirror (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {F P Q N : ℝ³}
    (hF : F ∈ convexHull ℝ (V : Set ℝ³)) (hP : P ∈ convexHull ℝ (V : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (V : Set ℝ³)) (hu : u ≠ 0)
    (hNP : ⟪N, P - F⟫ = 0) (hNQ : ⟪N, Q - F⟫ = 0) (hne : ⟪P - F, P - F⟫ ≠ ⟪Q - F, Q - F⟫)
    (hcone : ⟪u, u⟫ * (⟪P - F, P - F⟫ - ⟪Q - F, Q - F⟫) = ⟪u, P - F⟫ ^ 2 - ⟪u, Q - F⟫ ^ 2)
    (h : ∀ x ∈ V, x ∈ convexHull ℝ {F, Q, P} ∨ ∃ l m k : ℝ,
      x = F + l • (Q - F) + m • (P - F) + k • (u - (2 * ⟪N, u⟫ / ⟪N, N⟫) • N) ∧ Under V u (F + l • (P - F) + m • (Q - F))) : IsRupert V := by
  refine isRupert_of_swapped_pair hV hF hP hQ hu hne hcone ?_ ?_ ?_ h
  · by_cases hN : N = 0
    · simp [hN]
    have hN' : ⟪N, N⟫ ≠ 0 := inner_self_ne_zero.2 hN
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm N u]
    field_simp
    ring
  · rw [inner_sub_left, real_inner_smul_left, hNP, mul_zero, sub_zero]
  · rw [inner_sub_left, real_inner_smul_left, hNQ, mul_zero, sub_zero]

/-! ## Points strictly inside a triangle of the shadow -/

/-- A point is strictly inside the shadow if it is seen strictly inside a triangle of points of the solid. -/
theorem under_of_triangle {a b c y : ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (ha : a ∈ convexHull ℝ (V : Set ℝ³))
    (hb : b ∈ convexHull ℝ (V : Set ℝ³)) (hc : c ∈ convexHull ℝ (V : Set ℝ³)) (h1 : 0 < det3 (b - y) (c - y) u) (h2 : 0 < det3 (c - y) (a - y) u)
    (h3 : 0 < det3 (a - y) (b - y) u) : Under V u y := by
  obtain ⟨z, hz⟩ := hV
  have e : det3 (b - a) (c - a) u = det3 (b - y) (c - y) u + det3 (c - y) (a - y) u + det3 (a - y) (b - y) u := by coords
  have hD : 0 < det3 (b - a) (c - a) u := by rw [e]; positivity
  set D := det3 (b - a) (c - a) u with hDdef
  have hi : D⁻¹ * D = 1 := inv_mul_cancel₀ hD.ne'
  have hc1 := ContactPassage.cramer (b - a) (c - a) u (z - a)
  have hc2 := ContactPassage.cramer (b - a) (c - a) u (y - a)
  have e2 : det3 (y - a) (c - a) u = det3 (c - y) (a - y) u := by coords
  have e3 : det3 (b - a) (y - a) u = det3 (a - y) (b - y) u := by coords
  rw [e2, e3] at hc2
  rw [← hDdef] at hc1 hc2
  refine under_of_combo (k := ![a, b, c]) (c := ![D⁻¹ * det3 (b - y) (c - y) u, D⁻¹ * det3 (c - y) (a - y) u, D⁻¹ * det3 (a - y) (b - y) u])
    (a := ![1 - D⁻¹ * det3 (z - a) (c - a) u - D⁻¹ * det3 (b - a) (z - a) u, D⁻¹ * det3 (z - a) (c - a) u, D⁻¹ * det3 (b - a) (z - a) u])
    (r := -(D⁻¹ * det3 (b - a) (c - a) (z - a))) (s := -(D⁻¹ * det3 (b - a) (c - a) (y - a))) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i; exacts [ha, hb, hc]
  · intro i; fin_cases i; exacts [mul_pos (inv_pos.2 hD) h1, mul_pos (inv_pos.2 hD) h2, mul_pos (inv_pos.2 hD) h3]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hi - D⁻¹ * e
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := module) D⁻¹ • hc1 - hi • (z - a)
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h4 : D⁻¹ * det3 (b - y) (c - y) u = 1 - D⁻¹ * det3 (c - y) (a - y) u - D⁻¹ * det3 (a - y) (b - y) u := by
      linear_combination hi - D⁻¹ * e
    rw [h4]
    linear_combination (norm := module) D⁻¹ • hc2 - hi • (y - a)

end General

/-! ## Examples: all hypotheses can hold together -/

namespace Example

/-- Data of `example_generic`. -/
noncomputable def F : ℝ³ := !₂[(201 : ℝ), 204, -102]

/-- Data of `example_generic`. -/
noncomputable def P : ℝ³ := !₂[(-105 : ℝ), 196, 201]

/-- Data of `example_generic`. -/
noncomputable def Q : ℝ³ := !₂[(39983658 / 200105 : ℝ), -20797779 / 200105, 39712783 / 200105]

/-- Data of `example_generic`. -/
noncomputable def A₀ : ℝ³ := !₂[(287 : ℝ), 134, 131]

/-- Data of `example_generic`. -/
noncomputable def A₁ : ℝ³ := !₂[(136 : ℝ), 293, 135]

/-- Data of `example_generic`. -/
noncomputable def A₂ : ℝ³ := !₂[(130 : ℝ), 130, 289]

/-- Data of `example_generic`. -/
noncomputable def u : ℝ³ := !₂[(-97095 : ℝ), 52085, -80332]

/-- Data of `example_generic`. -/
noncomputable def w : ℝ³ := !₂[(-56703 : ℝ), 93299, 81692]

theorem interior_generic {V : Finset ℝ³} (h : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ V) : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  refine ContactMirror.interior_nonempty (h 0 (by simp)) (h F (by simp)) (h P (by simp)) (h A₀ (by simp)) ?_
  simp [det3, F, P, A₀]
  norm_num

theorem row_1 {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (h : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ V) :
    ∃ l m k : ℝ, P = 0 + l • (F - 0) + m • (Q - 0) + k • w ∧ Under V u (0 + l • (F - 0) + m • (P - 0)) := by
  refine ⟨2241782 / 4118111089, 420205375 / 4118111089, 364768178039 / 164810923892869, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [F, Q, w, P] <;> norm_num
  · refine under_of_triangle (a := P) (b := F) (c := Q) hV (subset_convexHull ℝ _ (h _ (by simp))) (subset_convexHull ℝ _ (h _ (by simp)))
      (subset_convexHull ℝ _ (h _ (by simp))) ?_ ?_ ?_ <;> simp [det3, F, P, u, Q] <;> norm_num

theorem row_4 {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (h : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ V) :
    ∃ l m k : ℝ, A₀ = 0 + l • (F - 0) + m • (Q - 0) + k • w ∧ Under V u (0 + l • (F - 0) + m • (P - 0)) := by
  refine ⟨9776042786 / 12354333267, 3353616453 / 4118111089, 505333497823 / 824054619464345, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [F, Q, w, A₀] <;> norm_num
  · refine under_of_triangle (a := P) (b := A₁) (c := F) hV (subset_convexHull ℝ _ (h _ (by simp))) (subset_convexHull ℝ _ (h _ (by simp)))
      (subset_convexHull ℝ _ (h _ (by simp))) ?_ ?_ ?_ <;> simp [det3, F, P, u, A₁] <;> norm_num

theorem row_5 {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (h : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ V) :
    ∃ l m k : ℝ, A₁ = 0 + l • (F - 0) + m • (Q - 0) + k • w ∧ Under V u (0 + l • (F - 0) + m • (P - 0)) := by
  refine ⟨10031685838 / 12354333267, 1512504821 / 4118111089, 1461989848476 / 824054619464345, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [F, Q, w, A₁] <;> norm_num
  · refine under_of_triangle (a := P) (b := A₁) (c := F) hV (subset_convexHull ℝ _ (h _ (by simp))) (subset_convexHull ℝ _ (h _ (by simp)))
      (subset_convexHull ℝ _ (h _ (by simp))) ?_ ?_ ?_ <;> simp [det3, F, P, u, A₁] <;> norm_num

theorem row_6 {V : Finset ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (h : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ V) :
    ∃ l m k : ℝ, A₂ = 0 + l • (F - 0) + m • (Q - 0) + k • w ∧ Under V u (0 + l • (F - 0) + m • (P - 0)) := by
  refine ⟨3411343531 / 12354333267, 3594504693 / 4118111089, 1451957531543 / 824054619464345, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [F, Q, w, A₂] <;> norm_num
  · refine under_of_triangle (a := P) (b := A₁) (c := F) hV (subset_convexHull ℝ _ (h _ (by simp))) (subset_convexHull ℝ _ (h _ (by simp)))
      (subset_convexHull ℝ _ (h _ (by simp))) ?_ ?_ ?_ <;> simp [det3, F, P, u, A₁] <;> norm_num

theorem cross_generic : cross (F - 0) (Q - 0) ≠ 0 := by
  intro h
  have := congrArg (fun v : ℝ³ => v 0) h
  simp [cross, F, Q] at this
  norm_num at this

local macro "num" : tactic => `(tactic| (
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [F, P, Q, u, w, cross, det3]
  try norm_num))

local macro "numv" : tactic => `(tactic| (
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  try norm_num))

theorem coneView_generic : coneView (F - 0) (Q - 0) ⟪u, F - 0⟫ (⟪u, P - 0⟫ - (⟪F - 0, P - 0⟫ - ⟪F - 0, Q - 0⟫) * ⟪u, u⟫ / ⟪u, F - 0⟫) ⟪w, cross (F - 0) (Q - 0)⟫ = w := by
  have h1 : ⟪u, F - 0⟫ = ⟪w, F - 0⟫ := by num
  have h2 : ⟪u, P - 0⟫ - (⟪F - 0, P - 0⟫ - ⟪F - 0, Q - 0⟫) * ⟪u, u⟫ / ⟪u, F - 0⟫ = ⟪w, Q - 0⟫ := by num
  rw [h2, h1]
  exact (eq_coneView cross_generic).symm

/-- **A solid close to the Septopert's family.** It has the ten faces of the Septopert, with the tip `0`. All 21 distances of vertices are different, so it has no symmetry. The copy has the contacts `0`, `F`, and `Q` at the
place of `P`. This is an instance of `isRupert_of_two_fixed`. -/
theorem isRupert_generic [DecidableEq ℝ³] : IsRupert {0, F, P, Q, A₀, A₁, A₂} := by
  have hm : ∀ x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Set ℝ³), x ∈ ({0, F, P, Q, A₀, A₁, A₂} : Finset ℝ³) := fun x hx => by simpa using hx
  have hV := interior_generic hm
  refine isRupert_of_two_fixed (u := u) (F₀ := 0) (F₁ := F) (P := P) (Q := Q) (δ := ⟪w, cross (F - 0) (Q - 0)⟫) hV (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) cross_generic rfl ?_ ?_ ?_ ?_ fun x hx => ?_
  · num
  · intro h
    have := congrArg (fun v : ℝ³ => v 0) h
    simp [u] at this
  · num
  · num
  · rw [coneView_generic]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inr (row_1 hV hm)
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inr (row_4 hV hm)
    · exact .inr (row_5 hV hm)
    · exact .inr (row_6 hV hm)

/-- An example for `isRupert_of_swapped_pair_self`. -/
theorem isRupert_swapped_self [DecidableEq ℝ³] : IsRupert {!₂[(0 : ℝ), -1, 0], !₂[(-1 : ℝ), 1, 1], !₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 1 / 2]} := by
  have hV : (interior (convexHull ℝ (({!₂[(0 : ℝ), -1, 0], !₂[(-1 : ℝ), 1, 1], !₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 1 / 2]} : Finset ℝ³) : Set ℝ³))).Nonempty := by
    refine ContactMirror.interior_nonempty (a := !₂[(0 : ℝ), -1, 0]) (b := !₂[(-1 : ℝ), 1, 1]) (c := !₂[(1 : ℝ), 1, 0]) (d := !₂[(0 : ℝ), 0, 1 / 2])
      (by simp) (by simp) (by simp) (by simp) ?_
    simp [det3]; norm_num
  refine isRupert_of_swapped_pair_self (u := !₂[(0 : ℝ), 0, 1]) (F := !₂[(0 : ℝ), -1, 0]) (P := !₂[(-1 : ℝ), 1, 1]) (Q := !₂[(1 : ℝ), 1, 0]) hV
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ?_ ?_ ?_ fun x hx => ?_
  · intro h
    have := congrArg (fun v : ℝ³ => v 2) h
    simp at this
  · numv
  · numv
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · refine .inr ⟨1 / 4, 1 / 4, 1 / 4, ?_, ?_⟩
      · ext i; fin_cases i <;> simp <;> norm_num
      · refine under_of_triangle (a := !₂[(0 : ℝ), -1, 0]) (b := !₂[(1 : ℝ), 1, 0]) (c := !₂[(-1 : ℝ), 1, 1]) hV (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ?_ ?_ ?_ <;> simp [det3] <;> norm_num

/-- The same solid and the same view `u`, with the mirror image of `u` as the second view: an example for `isRupert_of_swapped_pair_mirror`. -/
theorem isRupert_swapped_mirror [DecidableEq ℝ³] : IsRupert {!₂[(0 : ℝ), -1, 0], !₂[(-1 : ℝ), 1, 1], !₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 1 / 2]} := by
  have hV : (interior (convexHull ℝ (({!₂[(0 : ℝ), -1, 0], !₂[(-1 : ℝ), 1, 1], !₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 1 / 2]} : Finset ℝ³) : Set ℝ³))).Nonempty := by
    refine ContactMirror.interior_nonempty (a := !₂[(0 : ℝ), -1, 0]) (b := !₂[(-1 : ℝ), 1, 1]) (c := !₂[(1 : ℝ), 1, 0]) (d := !₂[(0 : ℝ), 0, 1 / 2])
      (by simp) (by simp) (by simp) (by simp) ?_
    simp [det3]; norm_num
  have hk : 2 * ⟪(!₂[(-2 : ℝ), 1, -4] : ℝ³), !₂[(0 : ℝ), 0, 1]⟫ / ⟪(!₂[(-2 : ℝ), 1, -4] : ℝ³), !₂[(-2 : ℝ), 1, -4]⟫ = -8 / 21 := by
    numv
  refine isRupert_of_swapped_pair_mirror (u := !₂[(0 : ℝ), 0, 1]) (N := !₂[(-2 : ℝ), 1, -4]) (F := !₂[(0 : ℝ), -1, 0]) (P := !₂[(-1 : ℝ), 1, 1])
    (Q := !₂[(1 : ℝ), 1, 0]) hV
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ?_ ?_ ?_ ?_ ?_ fun x hx => ?_
  · intro h
    have := congrArg (fun v : ℝ³ => v 2) h
    simp at this
  · numv
  · numv
  · numv
  · numv
  · rw [hk]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · refine .inr ⟨15 / 84, 31 / 84, -1 / 4, ?_, ?_⟩
      · ext i; fin_cases i <;> simp <;> norm_num
      · refine under_of_triangle (a := !₂[(0 : ℝ), -1, 0]) (b := !₂[(1 : ℝ), 1, 0]) (c := !₂[(-1 : ℝ), 1, 1]) hV (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ?_ ?_ ?_ <;> simp [det3] <;> norm_num

end Example

end MinimalityExtra.ContactScreen

end
