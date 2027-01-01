module

public import MinimalityExtra.TricappedInterval
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.TricappedRowsOfSixNumberings
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# The tetrahedron with three caps in the normal order of the cap numbers

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`. The numbers of the caps are
those of `IsCapWithNumbers`. `exists_normal`: a solid that is not locally Rupert has a numbering in which the numbers satisfy
`Order`. `isLocallyRupert_of_narrow`: two caps whose fold ratios at a corner have a sum below `1`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows

namespace MinimalityExtra.TricappedInequalities

/-- The solid with the ten faces and the nine numbers of its caps. -/
structure Caps (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) : Prop where
  inj : Function.Injective x
  solid : Solid x
  k1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃
  k2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃
  k3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂

/-- The normal order of the cap numbers. It exists for every solid that is not locally Rupert. -/
structure Order (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) : Prop where
  d10 : 0 < d₁
  d20 : 0 < d₂
  d30 : 0 < d₃
  b120 : 0 < b₁₂
  b130 : 0 < b₁₃
  b230 : 0 < b₂₃
  h12 : b₁₂ ≤ d₁
  h13 : b₁₃ ≤ d₁
  h23 : b₂₃ ≤ d₂
  h21 : d₂ < b₂₁
  h31 : d₃ < b₃₁
  h32 : d₃ < b₃₂
  p12 : d₁ * d₂ < b₁₂ * b₂₁
  p13 : d₁ * d₃ < b₁₃ * b₃₁
  p23 : d₂ * d₃ < b₂₃ * b₃₂

/-! ### The normal order -/

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

theorem capJ (h : Cap x d b i j k p) : IsCapWithNumbers x i j k p (d i) (b i j) (b i k) := by
  unfold IsCapWithNumbers
  linear_combination (norm := (simp only [D]; module)) (-1 : ℝ) • h.eq

theorem solid_of_hasFaces
    (h : ∀ f ∈ ([{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3,
        5}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) : Solid x := by
  intro t ht
  obtain ⟨φ, hφ⟩ := h t (by
    simp only [faces, mem_insert, mem_singleton] at ht
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using ht)
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), fun i hi j => ?_⟩
  have e : ∀ v : ℝ³, ⟪(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), v⟫ = φ v - φ 0 := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply]
    have h := φ.map_vadd 0 v
    simp only [vadd_eq_add, add_zero] at h
    change φ.linear v = _
    linarith
  rw [e, e, (hφ i).1 hi]
  refine ⟨fun hj => by rw [(hφ j).1 hj], fun hj => ?_⟩
  linarith [(hφ j).2 hj]

/-- A tent in the normal order gives a numbering of the solid in the normal order. -/
theorem normal_of_tent (hx : Function.Injective x) (hS : Solid x) (H : Tent x d b i j k p q r)
    (π : Equiv.Perm (Fin 7)) (hπ : ⇑π = ![0, i, j, k, r, p, q]) (hf : ∀ t ∈ faces, t.map π.toEmbedding ∈ faces)
    (a12 : b i j ≤ d i) (a13 : b i k ≤ d i) (a23 : b j k ≤ d j) :
    ∃ (y : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ), univ.image y = univ.image x ∧
      Caps y d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ ∧ Order d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ := by
  refine ⟨x ∘ π, d i, b i j, b i k, d j, b j i, b j k, d k, b k i, b k j, ?_, ⟨hx.comp π.injective, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← Finset.image_image, Finset.image_univ_equiv]
  · exact Solid.comp hS π hf
  · have := capJ H.ci
    unfold IsCapWithNumbers at this ⊢
    simpa [hπ] using this
  · have := capJ H.cj
    unfold IsCapWithNumbers at this ⊢
    simpa [hπ] using this
  · have := capJ H.ck
    unfold IsCapWithNumbers at this ⊢
    simpa [hπ] using this
  refine ⟨H.ci.d0, H.cj.d0, H.ck.d0, H.ci.b0, H.ci.b1, H.cj.b1, a12, a13, a23, ?_, ?_, ?_, H.ij, H.ik, H.jk⟩
  · exact lt_of_mul_lt_mul_left (H.ij.trans_le (mul_le_mul_of_nonneg_right a12 H.cj.b0.le)) H.ci.d0.le
  · exact lt_of_mul_lt_mul_left (H.ik.trans_le (mul_le_mul_of_nonneg_right a13 H.ck.b0.le)) H.ci.d0.le
  · exact lt_of_mul_lt_mul_left (H.jk.trans_le (mul_le_mul_of_nonneg_right a23 H.ck.b1.le)) H.cj.d0.le

set_option maxRecDepth 10000 in
/-- **The normal order.** The comparisons `b i j ≤ d i` form a transitive tournament on the corners of the base. -/
theorem exists_normal (hx : Function.Injective x) (hS : Solid x) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ∃ (y : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ), univ.image y = univ.image x ∧
      Caps y d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ ∧ Order d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ := by
  obtain ⟨d, b, H⟩ := Minimality.TricappedInterval.tent_of_solid hS
  have T1 := H.rot
  have T2 := H.rot.rot
  have S0 := H.swap
  have S1 := H.rot.swap
  have S2 := H.rot.rot.swap
  -- at least one comparison of each pair
  have one23 : b 2 3 ≤ d 2 ∨ b 3 2 ≤ d 3 := by
    by_contra h; push Not at h
    exact hN (Minimality.TricappedInterval.no_tie H hx h.2 h.1)
  have one12 : b 1 2 ≤ d 1 ∨ b 2 1 ≤ d 2 := by
    by_contra h; push Not at h
    exact hN (Minimality.TricappedInterval.no_tie T1 hx h.2 h.1)
  have one31 : b 3 1 ≤ d 3 ∨ b 1 3 ≤ d 1 := by
    by_contra h; push Not at h
    exact hN (Minimality.TricappedInterval.no_tie T2 hx h.2 h.1)
  have go : ∀ {i j k p q r : Fin 7}, Tent x d b i j k p q r → ∀ (hb : Function.Bijective ![0, i, j, k, r, p, q]),
      (∀ t ∈ faces, t.map (Equiv.ofBijective _ hb).toEmbedding ∈ faces) → b i j ≤ d i → b i k ≤ d i → b j k ≤ d j →
      ∃ (y : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ), univ.image y = univ.image x ∧
        Caps y d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ ∧ Order d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ :=
    fun T hb hf a12 a13 a23 => normal_of_tent hx hS T (Equiv.ofBijective _ hb) rfl hf a12 a13 a23
  by_cases c12 : b 1 2 ≤ d 1 <;> by_cases c23 : b 2 3 ≤ d 2 <;> by_cases c31 : b 3 1 ≤ d 3
  · -- the cycle 1 → 2 → 3 → 1
    have n21 : ¬ b 2 1 ≤ d 2 := fun h => by nlinarith [H.ij, mul_le_mul c12 h H.cj.b0.le H.ci.d0.le]
    have n32 : ¬ b 3 2 ≤ d 3 := fun h => by nlinarith [H.jk, mul_le_mul c23 h H.ck.b1.le H.cj.d0.le]
    have n13 : ¬ b 1 3 ≤ d 1 := fun h => by nlinarith [H.ik, mul_le_mul h c31 H.ck.b0.le H.ci.d0.le]
    exact absurd (Minimality.TricappedInterval.no_cycle H hx (not_le.1 n32) (not_le.1 n21) (not_le.1 n13)) hN
  · have a13 : b 1 3 ≤ d 1 := one31.resolve_left c31
    exact go H (by decide) (by decide) c12 a13 c23
  · have a32 : b 3 2 ≤ d 3 := one23.resolve_left c23
    exact go T1 (by decide) (by decide) c31 a32 c12
  · have a32 : b 3 2 ≤ d 3 := one23.resolve_left c23
    have a13 : b 1 3 ≤ d 1 := one31.resolve_left c31
    exact go S2 (by decide) (by decide) a13 c12 a32
  · have a21 : b 2 1 ≤ d 2 := one12.resolve_left c12
    exact go T2 (by decide) (by decide) c23 a21 c31
  · have a21 : b 2 1 ≤ d 2 := one12.resolve_left c12
    have a13 : b 1 3 ≤ d 1 := one31.resolve_left c31
    exact go S1 (by decide) (by decide) a21 c23 a13
  · have a21 : b 2 1 ≤ d 2 := one12.resolve_left c12
    have a32 : b 3 2 ≤ d 3 := one23.resolve_left c23
    exact go S0 (by decide) (by decide) a32 c31 a21
  · have a21 : b 2 1 ≤ d 2 := one12.resolve_left c12
    have a32 : b 3 2 ≤ d 3 := one23.resolve_left c23
    have a13 : b 1 3 ≤ d 1 := one31.resolve_left c31
    exact absurd (Minimality.TricappedInterval.no_cycle S0 hx (not_le.1 c12) (not_le.1 c23) (not_le.1 c31)) hN

theorem image_perm (x : Fin 7 → ℝ³) {p : Fin 7 → Fin 7} (hp : Function.Bijective p) : univ.image (x ∘ p) = univ.image x := by
  rw [← Finset.image_image, Finset.image_univ_of_surjective hp.2]

theorem cap_swap {x : Fin 7 → ℝ³} {i j k p : Fin 7} {d b c : ℝ} (h : IsCapWithNumbers x i j k p d b c) :
    IsCapWithNumbers x i k j p d c b := by
  unfold IsCapWithNumbers at h ⊢
  rw [show 1 + c + b - d = 1 + b + c - d by ring, ← h]
  abel

set_option maxRecDepth 10000 in
/-- The corners in the order `2, 3, 1`. -/
theorem caps231 {x : Fin 7 → ℝ³} {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ} (C : Caps x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) :
    Caps (x ∘ perm231) d₂ b₂₃ b₂₁ d₃ b₃₂ b₃₁ d₁ b₁₂ b₁₃ :=
  ⟨C.inj.comp perm231.injective, Solid.comp C.solid _ (by decide), cap_swap C.k2, cap_swap C.k3, C.k1⟩

set_option maxRecDepth 10000 in
/-- The corners in the order `1, 3, 2`. -/
theorem caps132 {x : Fin 7 → ℝ³} {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ} (C : Caps x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) :
    Caps (x ∘ perm132) d₁ b₁₃ b₁₂ d₃ b₃₁ b₃₂ d₂ b₂₁ b₂₃ :=
  ⟨C.inj.comp perm132.injective, Solid.comp C.solid _ (by decide), cap_swap C.k1, C.k3, C.k2⟩

/-! ### Two narrow caps -/

open Minimality.PathInTheBasePlane in
/-- Two caps whose fold ratios at the corner `1` have a sum below `1`. No bound for the numbers and no condition for the lengths is needed. -/
theorem isLocallyRupert_of_narrow {x : Fin 7 → ℝ³} {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ}
    (C : Caps x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) (h2 : 0 < b₂₁) (h3 : 0 < b₃₁)
    (narrow : d₃ * b₂₁ < (b₂₁ - d₂) * b₃₁) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨d, b, H, ⟨-, -, -⟩, ⟨rfl, rfl, -⟩, rfl, rfl, -⟩ := tent_of_numbers C.solid C.k1 C.k2 C.k3
  have k := folds H.rot C.inj hN
  rw [div_add_div _ _ h3.ne' h2.ne', one_le_div (mul_pos h3 h2)] at k
  linarith

end MinimalityExtra.TricappedInequalities
