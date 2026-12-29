module

public import MinimalityExtra.PerpendicularSide
public import MinimalityExtra.PentagonOutline

/-!
# The plane section of a bipyramid through a vertex and both apexes

Proofs of `BipyramidWithASideAcrossAPlaneIsLocallyRupert` and `RegularPentagonalBipyramidIsLocallyRupert`.

- `Coords`: The plane of `0`, `5`, `6`. The origin is the point `M` where the side `23` crosses the plane, `d` is `0`, `p` is `5`, `mu • d - lam • p` is `6`, and `α • p + β • d` is the point `K` of the segment `14`. The views are `lam • p - a • d`.
- `low_false`, `high_false`: If the angles at `5` and `6` are at least 90 degrees, then `K` is not below `0` and `M` in all these views, and not above them. This holds in every real inner product space. `end_a`, `end_b`, `end_c`: The three ends of the set of views.
- `quadrilateral`: These coordinates from the signs of four normals.
- `angle`: The angles at `5` and `6`.
- `level`, `same_case`: The two cases of `PentagonNextToAPerpendicularSideHasTwoPeaks` do not change on an interval of views.
- `Perp.isLocallyRupert`: The side is perpendicular to the plane.
- `reg_along`: The regular bipyramid.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SectionOfABipyramid

open Minimality.TricappedViews (on off off' gram)
open Minimality.SideWall (Edge)
open PlaneThroughTwoEdges (Bip Tilt left outer_of)
open PerpendicularSide (Along σ image_mirror ring)

/-! ### Algebra in the plane -/

section Plane

/-- A linear inequality on an open interval holds at the ends. -/
theorem at_ends {lo hi c₀ c₁ : ℝ} (h : lo < hi) (H : ∀ a ∈ Set.Ioo lo hi, c₀ + a * c₁ ≤ 0) : c₀ + lo * c₁ ≤ 0 ∧ c₀ + hi * c₁ ≤ 0 := by
  have c : IsClosed {a : ℝ | c₀ + a * c₁ ≤ 0} := isClosed_le (by fun_prop) continuous_const
  have k := closure_minimal (show Set.Ioo lo hi ⊆ {a : ℝ | c₀ + a * c₁ ≤ 0} from H) c
  rw [closure_Ioo h.ne] at k
  exact ⟨k (Set.left_mem_Icc.2 h.le), k (Set.right_mem_Icc.2 h.le)⟩

/-- `M Q` is an end of the arc. -/
theorem end_a {lam mu α β D y z : ℝ} (l0 : 0 < lam) (ml : mu ≤ lam) (s1 : α + β < 1) (ε : lam * β + α * (mu - 1) < lam)
    (q0 : 0 < mu * (mu * D - lam * y) - lam * (mu * y - lam * z)) (Q : mu * (mu * D - lam * y) - lam * (mu * y - lam * z) ≤ mu * D - lam * y)
    (low : lam * (α * z + β * y) - mu * (α * y + β * D) ≤ lam * y - mu * D) : False := by
  obtain ⟨e, he⟩ : ∃ e, e = mu * D - lam * y := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = mu * y - lam * z := ⟨_, rfl⟩
  have low' : e ≤ α * f + β * e := by rw [he, hf]; linarith
  rw [← he, ← hf] at q0 Q
  have e0 : 0 < e := q0.trans_le Q
  rcases le_total α 0 with h | h
  · have k1 := mul_le_mul_of_nonneg_left Q (neg_nonneg.2 h)
    have k2 := mul_lt_mul_of_pos_right ε e0
    have k3 := mul_le_mul_of_nonneg_left low' l0.le
    linarith
  · have k1 : lam * f < lam * e := by linarith [mul_le_mul_of_nonneg_right ml e0.le]
    have k2 := mul_le_mul_of_nonneg_left (lt_of_mul_lt_mul_left k1 l0.le).le h
    linarith [mul_lt_mul_of_pos_right s1 e0]

/-- `D Q` is an end of the arc. -/
theorem end_b {lam mu α β D y z : ℝ} (l0 : 0 < lam) (m1 : 1 ≤ mu) (β0 : 0 < β) (δ0 : 0 < lam * β + α * mu) (cs : y * y < D * z) (D0 : 0 < D)
    (q0 : 0 < mu * (mu * D - lam * y) - lam * (mu * y - lam * z)) (Q : mu * (mu * D - lam * y) - lam * (mu * y - lam * z) ≤ mu * D - lam * y)
    (low : lam * (α * z + β * y) - (mu - 1) * (α * y + β * D) ≤ 0) : False := by
  obtain ⟨e, he⟩ : ∃ e, e = mu * D - lam * y := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = mu * y - lam * z := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = mu * e - lam * f := ⟨_, rfl⟩
  have c : e * e < D * g := by
    have := mul_pos (mul_pos l0 l0) (sub_pos.2 cs)
    rw [hg, hf, he]; linarith
  rw [← he, ← hf, ← hg] at q0 Q
  have e0 : 0 < e := q0.trans_le Q
  have eD : e < D := lt_of_mul_lt_mul_right (c.trans_le (mul_le_mul_of_nonneg_left Q D0.le)) e0.le
  have low' : α * (y - f) + β * (D - e) ≤ 0 := by rw [he, hf]; linarith
  have b0 := mul_pos β0 (sub_pos.2 eD)
  have k : lam * (y - f) = mu * (D - e) - (e - g) := by rw [hg, he]; ring
  rcases le_total α 0 with h | h
  · have k1 := mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 Q)
    have k2 := mul_pos δ0 (sub_pos.2 eD)
    have k3 := mul_nonpos_of_nonneg_of_nonpos l0.le low'
    linarith [congrArg (α * ·) k]
  · have n : 0 < (D - e) - (e - g) := by
      by_contra! n
      nlinarith [sq_nonneg (D - e)]
    have k1 : 0 < lam * (y - f) := by rw [k]; linarith [mul_nonneg (sub_nonneg.2 m1) (sub_pos.2 eD).le]
    linarith [mul_nonneg h (pos_of_mul_pos_right k1 l0.le).le]

/-- `M P` is an end of the arc. -/
theorem end_c {lam mu α β y z : ℝ} (m0 : 0 < mu) (lm : lam ≤ mu) (β0 : 0 < β) (δ0 : 0 < lam * β + α * mu) (z0 : 0 < z) (P : z ≤ y) (low : α * z + β * y ≤ 0) : False := by
  have k1 := mul_le_mul_of_nonneg_left P β0.le
  have k2 : α + β ≤ 0 := by
    by_contra! h
    linarith [mul_pos h z0]
  nlinarith [mul_le_mul_of_nonneg_left k2 m0.le, mul_le_mul_of_nonneg_right lm β0.le]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coordinates of the section. -/
structure Coords (lam mu α β : ℝ) : Prop where
  l0 : 0 < lam
  m0 : 0 < mu
  ml : mu < 1 + lam
  β0 : 0 < β
  s1 : α + β < 1
  δ0 : 0 < lam * β + α * mu
  ε : lam * β + α * (mu - 1) < lam

/-- The names `p` and `q` exchanged. -/
theorem Coords.swap {lam mu α β : ℝ} (C : Coords lam mu α β) : Coords (1 / lam) (mu / lam) (-(α / lam)) (β + α * mu / lam) := by
  have l0 := C.l0
  have l := l0.ne'
  refine ⟨by positivity, div_pos C.m0 l0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ l0]; field_simp; linarith [C.ml]
  · have := div_pos C.δ0 l0; refine this.trans_eq ?_; field_simp
  · have := (div_lt_one l0).2 C.ε; refine lt_of_eq_of_lt ?_ this; field_simp; ring
  · have := div_pos C.β0 l0; refine this.trans_eq ?_; field_simp; ring
  · have := div_lt_div_of_pos_right C.s1 l0; refine lt_of_eq_of_lt ?_ this; field_simp; ring

/-- `K` is not below `0` and `M` in all the views. Example: `d = (-4, 0)`, `p = (-2, 1)`, `6 = (-2, -1)`, `K = (-2, 0)`, so `lam = mu = 1`, `α = 0` and `β = 1 / 2`. -/
theorem low_false {d p : F} {lam mu α β : ℝ} (C : Coords lam mu α β) (dp : ∀ r : ℝ, d ≠ r • p) (p0 : p ≠ 0) (P : ⟪p, p⟫ ≤ ⟪d, p⟫) (Q : ⟪mu • d - lam • p, mu • d - lam • p⟫ ≤ ⟪d, mu • d - lam • p⟫)
    (low : ∀ a, 0 < a → mu - 1 < a → a < lam → a < mu → ⟪lam • p - a • d, α • p + β • d⟫ ≤ 0 ∧ ⟪lam • p - a • d, α • p + β • d⟫ ≤ ⟪lam • p - a • d, d⟫) : False := by
  obtain ⟨l0, m0, ml, β0, s1, δ0, ε⟩ := C
  have z0 := real_inner_self_pos.2 p0
  have d0 : d ≠ 0 := fun h => dp 0 (by rw [h, zero_smul])
  have D0 := real_inner_self_pos.2 d0
  have cs : ⟪d, p⟫ * ⟪d, p⟫ < ⟪d, d⟫ * ⟪p, p⟫ := by
    have k := real_inner_self_pos.2 (sub_ne_zero.2 (dp (⟪d, p⟫ / ⟪p, p⟫)))
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm d p] at k
    have := mul_pos k z0
    field_simp at this
    linarith
  have qn : mu • d - lam • p ≠ 0 := fun h => dp (lam / mu) (by
    rw [sub_eq_zero] at h; rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ m0.ne', one_smul])
  have q0 := real_inner_self_pos.2 qn
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm d p] at Q q0 low
  set D := ⟪d, d⟫
  set y := ⟪d, p⟫
  set z := ⟪p, p⟫
  have lt : max 0 (mu - 1) < min lam mu := max_lt (lt_min l0 m0) (lt_min (by linarith) (by linarith))
  have e1 := at_ends (c₀ := lam * (α * z + β * y)) (c₁ := -(α * y + β * D)) lt fun a h => by
    have := (low a ((le_max_left _ _).trans_lt h.1) ((le_max_right _ _).trans_lt h.1) (h.2.trans_le (min_le_left _ _)) (h.2.trans_le (min_le_right _ _))).1
    linarith
  have e2 := at_ends (c₀ := lam * (α * z + β * y) - lam * y) (c₁ := -(α * y + β * D) + D) lt fun a h => by
    have := (low a ((le_max_left _ _).trans_lt h.1) ((le_max_right _ _).trans_lt h.1) (h.2.trans_le (min_le_left _ _)) (h.2.trans_le (min_le_right _ _))).2
    linarith
  rcases le_total mu lam with h | h
  · rw [min_eq_right h] at e2
    exact end_a (D := D) (y := y) (z := z) l0 h s1 ε (by linarith) (by linarith) (by linarith [e2.2])
  rcases le_total 1 mu with h' | h'
  · rw [max_eq_right (by linarith)] at e1
    exact end_b (D := D) (y := y) (z := z) l0 h' β0 δ0 cs D0 (by linarith) (by linarith) (by linarith [e1.1])
  · rw [max_eq_left (by linarith)] at e1
    refine end_c m0 h β0 δ0 z0 P ?_
    by_contra! k
    linarith [mul_pos l0 k, e1.1]

/-- The other half: exchange `p` and `q`. -/
theorem high_false {d p : F} {lam mu α β : ℝ} (C : Coords lam mu α β) (dp : ∀ r : ℝ, d ≠ r • p) (p0 : p ≠ 0) (P : ⟪p, p⟫ ≤ ⟪d, p⟫) (Q : ⟪mu • d - lam • p, mu • d - lam • p⟫ ≤ ⟪d, mu • d - lam • p⟫)
    (high : ∀ a, 0 < a → mu - 1 < a → a < lam → a < mu → 0 ≤ ⟪lam • p - a • d, α • p + β • d⟫ ∧ ⟪lam • p - a • d, d⟫ ≤ ⟪lam • p - a • d, α • p + β • d⟫) : False := by
  have l0 := C.l0
  have l := l0.ne'
  have m0 := C.m0
  obtain ⟨q, hq⟩ : ∃ q, q = mu • d - lam • p := ⟨_, rfl⟩
  have ep : (mu / lam) • d - (1 / lam) • q = p := by rw [hq]; match_scalars <;> field_simp; ring
  have ek : (-(α / lam)) • q + (β + α * mu / lam) • d = α • p + β • d := by rw [hq]; match_scalars <;> field_simp; ring
  have dq : ∀ r : ℝ, d ≠ r • q := fun r h => by
    have h' : (1 - r * mu) • d = (-(r * lam)) • p := by
      rw [sub_smul, one_smul]; nth_rw 1 [h]; rw [hq]; module
    by_cases z : 1 - r * mu = 0
    · have r0 : r ≠ 0 := by rintro rfl; simp at z
      rw [z, zero_smul] at h'
      exact p0 ((smul_eq_zero.1 h'.symm).resolve_left (neg_ne_zero.2 (mul_ne_zero r0 l)))
    · exact dp ((1 - r * mu)⁻¹ * -(r * lam)) (by rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ z, one_smul])
  have q0 : q ≠ 0 := fun h => dp (lam / mu) (by
    rw [hq, sub_eq_zero] at h; rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ m0.ne', one_smul])
  refine low_false C.swap dq q0 (by rw [hq]; exact Q) (by rw [ep]; exact P) fun a a0 a1 a2 a3 => ?_
  rw [ek]
  have e : (1 / lam) • q - a • d = (-(1 / lam)) • (lam • p - (mu - lam * a) • d) := by rw [hq]; match_scalars <;> field_simp
  rw [e, real_inner_smul_left, real_inner_smul_left]
  have a1' : mu - lam < lam * a := by have := mul_lt_mul_of_pos_left a1 l0; field_simp at this; linarith
  have a2' : lam * a < 1 := by have := mul_lt_mul_of_pos_left a2 l0; field_simp at this; linarith
  have a3' : lam * a < mu := by have := mul_lt_mul_of_pos_left a3 l0; field_simp at this; linarith
  obtain ⟨h1, h2⟩ := high (mu - lam * a) (by linarith) (by linarith) (by linarith) (by linarith [mul_pos l0 a0])
  have i := (one_div_pos.2 l0).le
  exact ⟨by linarith [mul_nonneg i h1], by linarith [mul_le_mul_of_nonneg_left h2 i]⟩

end Plane

/-! ### The section -/

/-- A vector perpendicular to `n` is a combination of two independent ones. -/
theorem in_plane {n p d y : ℝ³} (np : ⟪n, p⟫ = 0) (nd : ⟪n, d⟫ = 0) (ny : ⟪n, y⟫ = 0) (h : det3 p d n ≠ 0) : ∃ a b : ℝ, y = a • p + b • d := by
  have e := TwoWalls.coordinates h y
  refine ⟨_, _, e.trans (add_eq_left.2 ?_)⟩
  have n0 : 0 < ⟪n, n⟫ := real_inner_self_pos.2 (by rintro rfl; simp [det3] at h)
  have := congrArg (⟪n, ·⟫) e
  simp only [inner_add_right, real_inner_smul_right, np, nd, ny, mul_zero, zero_add] at this
  rw [(mul_eq_zero.1 this.symm).resolve_right n0.ne', zero_smul]

/-- The quadrilateral `d p 0 q` and the point `k` in it, in coordinates. `F` and `G` are the normals at the sides `0 p` and `0 q`, and `F'`, `G'` those at `d p` and `d q`. -/
theorem quadrilateral {n d p q k F F' G G' : ℝ³} (n0 : n ≠ 0) (nd : ⟪n, d⟫ = 0) (np : ⟪n, p⟫ = 0) (nq : ⟪n, q⟫ = 0) (nk : ⟪n, k⟫ = 0)
    (Fn : ⟪F, n⟫ = 0) (Fp : ⟪F, p⟫ = 0) (Fd : ⟪F, d⟫ < 0) (Fq : ⟪F, q⟫ < 0) (Fk : ⟪F, k⟫ < 0)
    (Gq : ⟪G, q⟫ = 0) (Gd : ⟪G, d⟫ < 0) (Gp : ⟪G, p⟫ < 0) (Gk : ⟪G, k⟫ < 0)
    (Fd' : 0 < ⟪F', d⟫) (Fp' : ⟪F', p⟫ = ⟪F', d⟫) (Fq' : ⟪F', q⟫ < ⟪F', d⟫) (Fk' : ⟪F', k⟫ < ⟪F', d⟫)
    (Gd' : 0 < ⟪G', d⟫) (Gq' : ⟪G', q⟫ = ⟪G', d⟫) (Gk' : ⟪G', k⟫ < ⟪G', d⟫) :
    ∃ lam mu α β : ℝ, Coords lam mu α β ∧ q = mu • d - lam • p ∧ k = α • p + β • d ∧ ∀ r : ℝ, d ≠ r • p := by
  have nn := real_inner_self_pos.2 n0
  have h : det3 p d n ≠ 0 := fun h => by
    have g := gram F F' n p d n
    have h' : Minimality.det3 p d n = 0 := by rw [← h]; simp only [det3, Minimality.det3_expand]
    rw [h', Fp, Fn, Fp', np, nd] at g
    linarith [mul_pos (mul_pos (neg_pos.2 Fd) Fd') nn]
  obtain ⟨a, b, eq⟩ := in_plane np nd nq h
  obtain ⟨α, β, ek⟩ := in_plane np nd nk h
  have v : ∀ m : ℝ³, ⟪m, q⟫ = a * ⟪m, p⟫ + b * ⟪m, d⟫ ∧ ⟪m, k⟫ = α * ⟪m, p⟫ + β * ⟪m, d⟫ := fun m => by
    rw [eq, ek]; simp only [inner_add_right, real_inner_smul_right, and_self]
  have b0 : 0 < b := by have := (v F).1; rw [Fp] at this; by_contra! h; nlinarith
  have β0 : 0 < β := by have := (v F).2; rw [Fp] at this; by_contra! h; nlinarith
  have g1 := (v G).1
  rw [Gq] at g1
  have a0 : a < 0 := by by_contra! h; nlinarith [mul_neg_of_pos_of_neg b0 Gd]
  have s1 : α + β < 1 := by have := (v F').2; rw [Fp'] at this; by_contra! h; nlinarith
  have ml : b < 1 + -a := by have := (v F').1; rw [Fp'] at this; by_contra! h; nlinarith
  have δ0 : 0 < -a * β + α * b := by
    have g2 := (v G).2
    have : (-a * β + α * b) * ⟪G, d⟫ = -a * ⟪G, k⟫ := by linear_combination a * g2 - α * g1
    by_contra! h
    nlinarith [mul_pos_of_neg_of_neg a0 Gk]
  have ε : -a * β + α * (b - 1) < -a := by
    have g1' := (v G').1
    have g2 := (v G').2
    rw [Gq'] at g1'
    have : (-a * β + α * (b - 1)) * ⟪G', d⟫ = -a * ⟪G', k⟫ := by linear_combination a * g2 - α * g1'
    by_contra! h
    nlinarith [mul_pos (neg_pos.2 a0) (sub_pos.2 Gk')]
  refine ⟨-a, b, α, β, ⟨neg_pos.2 a0, b0, ml, β0, s1, δ0, ε⟩, by rw [eq]; module, ek, fun r e => ?_⟩
  rw [e, real_inner_smul_right, Fp, mul_zero] at Fd
  exact lt_irrefl _ Fd

/-! ### The angles at the apexes -/

variable {x : Fin 7 → ℝ³} {s : ℝ} {p q : Fin 7} {A B U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-- The angle at the apex `p` between `0` and `2` is at least 90 degrees. -/
theorem angle (H : Bip x s p q A B) (k0 : 0 < ⟪A 0, x 2 - x 3⟫) (l0 : 0 < ⟪B 0, x 2 - x 3⟫) (k4 : ⟪A 4, x 2 - x 3⟫ < 0) (l4 : ⟪B 4, x 2 - x 3⟫ < 0)
    (p0 : ⟪x 2 - x 3, x p - x 0⟫ = 0) (q0 : ⟪x 2 - x 3, x q - x 0⟫ = 0) (h2 : 0 < ⟪x 2 - x 3, x 2 - x 0⟫) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x 0 - x p, x 2 - x p⟫ ≤ 0 := by
  by_contra! h
  have h' : 0 < ⟪x p - x 0, x p - x 2⟫ := by rw [← neg_sub (x 0), ← neg_sub (x 2), inner_neg_neg]; exact h
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt h' (-⟪x p - x 0, x q - x 2⟫)
  have a1 : 0 < ⟪A 1, x 2 - x 3⟫ := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> exact off' H.a1 2 3
  have b1 : 0 < ⟪B 1, x 2 - x 3⟫ := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> exact off' H.b1 2 3
  have a2 : ⟪A 2, x 2 - x 3⟫ = 0 ∧ ⟪A 2, x p - x 2⟫ = 0 ∧ ⟪A 2, x q - x 2⟫ < 0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq
    · exact ⟨on H.a2 2 3, on H.a2 5 2, off H.a2 6 2⟩
    · exact ⟨on H.a2 2 3, on H.a2 6 2, off H.a2 5 2⟩
  have b2 : ⟪B 2, x 2 - x 3⟫ = 0 ∧ ⟪B 2, x q - x 2⟫ = 0 ∧ ⟪B 2, x p - x 2⟫ < 0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq
    · exact ⟨on H.b2 2 3, on H.b2 6 2, off H.b2 5 2⟩
    · exact ⟨on H.b2 2 3, on H.b2 5 2, off H.b2 6 2⟩
  obtain ⟨w, T⟩ := H.tilt (x 2 - x 3) ((x p - x 2) + η • (x q - x 2))
  have ta := T.An 2 (.inr ⟨a2.1, by rw [inner_add_right, real_inner_smul_right, a2.2.1, zero_add]; exact mul_neg_of_pos_of_neg η0 a2.2.2⟩)
  have tb := T.Bn 2 (.inr ⟨b2.1, by rw [inner_add_right, real_inner_smul_right, b2.2.1, mul_zero, add_zero]; exact b2.2.2⟩)
  have a0 := T.Ap 0 (.inl k0)
  have w0 : w ≠ 0 := by rintro rfl; simp at a0
  have z : ∀ i j, ⟪x i - x j, x 2 - x 3⟫ = ⟪x 2 - x 3, x i - x 0⟫ - ⟪x 2 - x 3, x j - x 0⟫ := fun i j => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right, real_inner_comm]
  have c1 := T.xp p 0 (.inr ⟨by rw [real_inner_comm, p0], by rw [inner_add_right, real_inner_smul_right]; linarith⟩)
  have c2 := T.xp 2 p (.inl (by rw [z, p0]; linarith))
  have c3 := T.xp 2 q (.inl (by rw [z, q0]; linarith))
  exact hL (H.quad w0 (.inr (.inl rfl)) (H.edge_p0 a0 (T.An 4 (.inl k4))) (H.edge_0q (T.Bp 0 (.inl l0)) (T.Bn 4 (.inl l4))) (H.edge_q.2.1 (T.Bp 1 (.inl b1)) tb) (H.edge_p.2.1 (T.Ap 1 (.inl a1)) ta)
    (.inl ⟨.inl c1, .inr c3, .inl c2⟩))

/-! ### The ring views -/

/-- If all vertices of the pentagon have the same height, then the pentagon is a flat outline. -/
theorem level (H : Bip x s 5 6 U V) (hu : ∀ i, 0 < ⟪U i, u⟫ ∧ ⟪V i, u⟫ < 0) (h : ∀ i : Fin 5, ⟪x (![0, 1, 2, 3, 4] i), u⟫ = ⟪x 0, u⟫) : IsLocallyRupert (univ.image x) := by
  have u0 : u ≠ 0 := by rintro rfl; have := (hu 0).1; simp at this
  have E : ∀ m : Fin 5, Edge x s u ((![0, 1, 2, 3, 4] : Fin 5 → Fin 7) m) ((![0, 1, 2, 3, 4] : Fin 5 → Fin 7) (m + 1)) := by
    intro m; fin_cases m
    exacts [H.s0p.edge H.hx 6 H.a0 H.b0 (hu 0).1 (hu 0).2, H.s1p.edge H.hx 6 H.a1 H.b1 (hu 1).1 (hu 1).2, H.s2p.edge H.hx 6 H.a2 H.b2 (hu 2).1 (hu 2).2,
      H.s3p.edge H.hx 6 H.a3 H.b3 (hu 3).1 (hu 3).2, H.s4p.edge H.hx 6 H.a4 H.b4 (hu 4).1 (hu 4).2]
  have n : ∀ m : Fin 5, (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) m ≠ (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) (m + 1) := by decide
  refine flatOutlineIsLocallyRupert 7 2 x u ![0, 1, 2, 3, 4] (by decide) (EdgeRow.outline_of_sign (σ := s) u0 fun m c c1 c2 => lt_of_lt_of_eq (left H.hx (n m) (E m) c c1 c2) ?_)
    (Minimality.coplanar_of_plane (N := u) (c := ⟪x 0, u⟫) u0 ?_)
  · simp only [LeverPentagon.S, det3, Minimality.det3_expand]
  · rintro _ ⟨i, rfl⟩
    rw [real_inner_comm]; exact h i

/-- The first case of `ring`: `0` and `2` are at least as high as `1` and `4`. -/
def Low (x : Fin 7 → ℝ³) (u : ℝ³) : Prop := ⟪x 1, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 1, u⟫ ≤ ⟪x 2, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 2, u⟫

/-- The second case. -/
def High (x : Fin 7 → ℝ³) (u : ℝ³) : Prop := ⟪x 0, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 4, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 4, u⟫

/-- On an interval of ring views, the case is always the same. -/
theorem same_case (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) {I : Set ℝ} (hI : IsPreconnected I) {f : ℝ → ℝ³} (hf : Continuous f)
    (hu : ∀ a ∈ I, ∀ i, 0 < ⟪U i, f a⟫ ∧ ⟪V i, f a⟫ < 0) (z : ∀ a ∈ I, ⟪x 2 - x 3, f a⟫ = 0) : (∀ a ∈ I, Low x (f a)) ∨ ∀ a ∈ I, High x (f a) := by
  have c : ∀ a ∈ I, Low x (f a) ∨ High x (f a) := fun a ha => (ring H (fun i _ => hu a ha i) (hu a ha 2).1.le (hu a ha 2).2.le (z a ha)).resolve_left hL
  by_contra! k
  obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := k
  have g : ∀ i j, IsClosed {a | ⟪x i, f a⟫ ≤ ⟪x j, f a⟫} := fun i j => isClosed_le (by fun_prop) (by fun_prop)
  have c1 : IsClosed {a | Low x (f a)} := (g 1 0).inter ((g 4 0).inter ((g 1 2).inter (g 4 2)))
  have c2 : IsClosed {a | High x (f a)} := (g 0 1).inter ((g 0 4).inter ((g 2 1).inter (g 2 4)))
  obtain ⟨m, m1, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := isPreconnected_closed_iff.1 hI _ _ c1 c2 c ⟨b, b1, (c b b1).resolve_right b2⟩ ⟨a, a1, (c a a1).resolve_left a2⟩
  have e := z m m1
  rw [inner_sub_left] at e
  refine hL (level H (hu m m1) fun i => ?_)
  fin_cases i
  · rfl
  · change ⟪x 1, f m⟫ = _; linarith
  · change ⟪x 2, f m⟫ = _; linarith
  · change ⟪x 3, f m⟫ = _; linarith
  · change ⟪x 4, f m⟫ = _; linarith

/-! ### The perpendicular side -/

/-- The side `23` is perpendicular to the plane of `0`, `5`, `6`. -/
structure Perp (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Along x U V where
  p5 : ⟪x 2 - x 3, x 5 - x 0⟫ = 0
  p6 : ⟪x 2 - x 3, x 6 - x 0⟫ = 0

theorem Perp.mirror (W : Perp x U V) : Perp (fun i => x (σ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] := by
  refine ⟨W.toAlong.mirror, ?_, ?_⟩
  · change ⟪x 3 - x 2, x 5 - x 0⟫ = 0; rw [← neg_sub, inner_neg_left, W.p5, neg_zero]
  · change ⟪x 3 - x 2, x 6 - x 0⟫ = 0; rw [← neg_sub, inner_neg_left, W.p6, neg_zero]

theorem Perp.det (W : Perp x U V) (y : ℝ³) : det3 (x 5 - x 0) (x 6 - x 0) y * ⟪x 2 - x 3, x 2 - x 3⟫ = det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) * ⟪x 2 - x 3, y⟫ := by
  have e : ∀ p q n y : ℝ³, det3 p q y * ⟪n, n⟫ = det3 p q n * ⟪n, y⟫ - ⟪n, p⟫ * det3 y q n - ⟪n, q⟫ * det3 p y n := fun p q n y => by
    simp only [det3, Minimality.TricappedViews.inner3]; ring
  rw [e, W.p5, W.p6]; ring

theorem side_pos (H : Bip x s 5 6 U V) : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide)))

theorem Perp.det_ne (W : Perp x U V) (H : Bip x s 5 6 U V) : det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) ≠ 0 := fun h => by
  have e := W.det (x 4 - x 0)
  rw [h, zero_mul] at e
  have e' := (mul_eq_zero.1 e).resolve_right (side_pos H).ne'
  have k := H.s4p 6 (by decide)
  have : -Minimality.det3 (x 0 - x 4) (x 5 - x 4) (x 6 - x 4) = det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) := by simp only [det3, Minimality.det3_expand, PiLp.sub_apply]; ring
  rw [this, e', mul_zero] at k
  exact lt_irrefl _ k

theorem Perp.sides (W : Perp x U V) (H : Bip x s 5 6 U V) : 0 ≤ ⟪x 2 - x 3, x 2 - x 0⟫ ∧ ⟪x 2 - x 3, x 3 - x 0⟫ ≤ 0 := by
  have nn := side_pos H
  have e : ⟪x 2 - x 3, x 2 - x 0⟫ - ⟪x 2 - x 3, x 3 - x 0⟫ = ⟪x 2 - x 3, x 2 - x 3⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have e2 := W.det (x 2 - x 0)
  have e3 := W.det (x 3 - x 0)
  have D := mul_self_pos.2 (W.det_ne H)
  have k : (det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3)) * (⟪x 2 - x 3, x 2 - x 0⟫ * ⟪x 2 - x 3, x 3 - x 0⟫) ≤ 0 := by
    have := mul_nonneg (mul_self_nonneg ⟪x 2 - x 3, x 2 - x 3⟫) (neg_nonneg.2 W.f)
    linear_combination this - ⟪x 2 - x 3, x 2 - x 3⟫ * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * e2 - det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 3) * ⟪x 2 - x 3, x 2 - x 0⟫ * e3
  have k' : ⟪x 2 - x 3, x 2 - x 0⟫ * ⟪x 2 - x 3, x 3 - x 0⟫ ≤ 0 := by
    by_contra! h
    linarith [mul_pos D h]
  constructor <;> by_contra! h <;> nlinarith

/-- `1` is on the same side of the plane as `2`. -/
theorem Perp.side1 (W : Perp x U V) (H : Bip x s 5 6 U V) : 0 < ⟪x 2 - x 3, x 1 - x 0⟫ := by
  obtain ⟨r, t, e, hy⟩ : ∃ r t e : ℝ, x 1 - x 0 = r • (x 5 - x 0) + t • (x 6 - x 0) + e • (x 2 - x 3) := ⟨_, _, _, TwoWalls.coordinates (W.det_ne H) _⟩
  have v : ∀ m : ℝ³, ⟪m, x 1 - x 0⟫ = r * ⟪m, x 5 - x 0⟫ + t * ⟪m, x 6 - x 0⟫ + e * ⟪m, x 2 - x 3⟫ := fun m => by
    rw [hy]; simp only [inner_add_right, real_inner_smul_right]
  have h0 := v (U 0)
  have h4 := v (U 4)
  rw [on H.a0 1 0, on H.a0 5 0] at h0
  rw [on H.a4 5 0] at h4
  have c0 := off H.a0 6 0
  have c4 := off H.a4 6 0
  have c1 := off H.a4 1 0
  have e0 : 0 < e := by
    by_contra! h
    have t0 : t ≤ 0 := by
      by_contra! h'
      linarith [mul_neg_of_pos_of_neg h' c0, mul_nonneg (neg_nonneg.2 h) W.k0.le]
    linarith [mul_nonneg_of_nonpos_of_nonpos t0 c4.le, mul_nonneg_of_nonpos_of_nonpos h W.k4.le]
  rw [v, W.p5, W.p6]
  linarith [mul_pos e0 (side_pos H)]

theorem Perp.side4 (W : Perp x U V) : ⟪x 2 - x 3, x 4 - x 0⟫ < 0 := by
  obtain ⟨s', H'⟩ := W.mirror.bip
  have h : 0 < ⟪x 3 - x 2, x 4 - x 0⟫ := W.mirror.side1 H'
  rw [← neg_sub, inner_neg_left] at h
  linarith

/-- The angles at both apexes between `0` and the side. -/
theorem Perp.angles (W : Perp x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x 0 - x 5, x 2 - x 5⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 := by
  obtain ⟨h2, h3⟩ := W.sides H
  rcases h2.lt_or_eq with h | h
  · exact ⟨angle H W.k0 W.l0 W.k4 W.l4 W.p5 W.p6 h hL, angle H.swap W.l0 W.k0 W.l4 W.k4 W.p6 W.p5 h hL⟩
  · have nn := side_pos H
    have e : ⟪x 2 - x 3, x 2 - x 0⟫ - ⟪x 2 - x 3, x 3 - x 0⟫ = ⟪x 2 - x 3, x 2 - x 3⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    obtain ⟨s', H'⟩ := W.mirror.bip
    have W' := W.mirror
    have h' : 0 < ⟪x 3 - x 2, x 3 - x 0⟫ := by rw [← neg_sub, inner_neg_left]; linarith
    have hL' : ¬ IsLocallyRupert (univ.image fun i => x (σ i)) := by rw [image_mirror]; exact hL
    have a5 : ⟪x 0 - x 5, x 3 - x 5⟫ ≤ 0 := angle H' W'.k0 W'.l0 W'.k4 W'.l4 W'.p5 W'.p6 h' hL'
    have a6 : ⟪x 0 - x 6, x 3 - x 6⟫ ≤ 0 := angle H'.swap W'.l0 W'.k0 W'.l4 W'.k4 W'.p6 W'.p5 h' hL'
    have c : ∀ i, ⟪x 2 - x 3, x i - x 0⟫ = 0 → ⟪x 0 - x i, x 2 - x i⟫ = ⟪x 0 - x i, x 3 - x i⟫ := fun i hi => by
      rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right, ← neg_sub (x i), inner_neg_left, real_inner_comm, hi, neg_zero]
    exact ⟨(c 5 W.p5).trans_le a5, (c 6 W.p6).trans_le a6⟩

/-- The theorem in the perpendicular case. -/
theorem Perp.isLocallyRupert (W : Perp x U V) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  have nn := side_pos H
  obtain ⟨h2, h3⟩ := W.sides H
  have h1 := W.side1 H
  have h4 := W.side4
  obtain ⟨g5, g6⟩ := W.angles H hL
  have e : ⟪x 2 - x 3, x 2 - x 0⟫ - ⟪x 2 - x 3, x 3 - x 0⟫ = ⟪x 2 - x 3, x 2 - x 3⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  -- the point `M` where the side crosses the plane
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪x 2 - x 3, x 2 - x 0⟫ / ⟪x 2 - x 3, x 2 - x 3⟫ := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one nn]; linarith
  have tn : t * ⟪x 2 - x 3, x 2 - x 3⟫ = ⟪x 2 - x 3, x 2 - x 0⟫ := by rw [ht, div_mul_cancel₀ _ nn.ne']
  obtain ⟨M, hM⟩ : ∃ M, M = x 2 - t • (x 2 - x 3) := ⟨_, rfl⟩
  have vM : ∀ m y : ℝ³, ⟪m, y - M⟫ = (1 - t) * ⟪m, y - x 2⟫ + t * ⟪m, y - x 3⟫ := fun m y => by
    rw [hM, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]; congr 1; module
  have nM : ⟪x 2 - x 3, M - x 0⟫ = 0 := by
    rw [hM, sub_right_comm, inner_sub_right, real_inner_smul_right, tn, sub_self]
  have nm : ∀ y, ⟪x 2 - x 3, y - x 0⟫ = 0 → ⟪x 2 - x 3, y - M⟫ = 0 := fun y h => by rw [← sub_sub_sub_cancel_right y M (x 0), inner_sub_right, h, nM, sub_zero]
  have pos : ∀ {m y : ℝ³}, 0 < ⟪m, y - x 2⟫ → 0 < ⟪m, y - x 3⟫ → 0 < ⟪m, y - M⟫ := fun {m y} a b => by
    rw [vM]
    rcases t0.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t1) a.le) (mul_pos h b)
    · rw [← h]; simpa using a
  have nneg : ∀ {m y : ℝ³}, 0 ≤ ⟪m, y - x 2⟫ → 0 ≤ ⟪m, y - x 3⟫ → 0 ≤ ⟪m, y - M⟫ := fun {m y} a b => by
    rw [vM]; exact add_nonneg (mul_nonneg (sub_nonneg.2 t1) a) (mul_nonneg t0 b)
  have eq2 : ∀ {m y : ℝ³}, ⟪m, x 2 - x 3⟫ = 0 → ⟪m, y - M⟫ = ⟪m, y - x 2⟫ := fun {m y} a => by
    rw [hM, sub_sub_eq_add_sub, add_sub_right_comm, inner_add_right, real_inner_smul_right, a, mul_zero, add_zero]
  -- the point `K` where the line from `1` to `4` crosses the plane
  obtain ⟨a, b, a0, b0, ab, abn⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * ⟪x 2 - x 3, x 1 - x 0⟫ + b * ⟪x 2 - x 3, x 4 - x 0⟫ = 0 := by
    have d : 0 < ⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫ := by linarith
    exact ⟨-⟪x 2 - x 3, x 4 - x 0⟫ / (⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫), ⟪x 2 - x 3, x 1 - x 0⟫ / (⟪x 2 - x 3, x 1 - x 0⟫ - ⟪x 2 - x 3, x 4 - x 0⟫), div_pos (by linarith) d, div_pos h1 d,
      by field_simp; ring, by field_simp; ring⟩
  obtain ⟨K, hK⟩ : ∃ K, K = a • x 1 + b • x 4 := ⟨_, rfl⟩
  have vK : ∀ m y : ℝ³, ⟪m, K - y⟫ = a * ⟪m, x 1 - y⟫ + b * ⟪m, x 4 - y⟫ := fun m y => by
    rw [hK, ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]; congr 1
    have : y = a • y + b • y := by rw [← add_smul, ab, one_smul]
    nth_rw 1 [this]; module
  have neg : ∀ {m y : ℝ³}, ⟪m, x 1 - y⟫ ≤ 0 → ⟪m, x 4 - y⟫ ≤ 0 → ⟪m, x 1 - y⟫ < 0 ∨ ⟪m, x 4 - y⟫ < 0 → ⟪m, K - y⟫ < 0 := fun {m y} h h' h'' => by
    rw [vK]
    rcases h'' with k | k
    · linarith [mul_neg_of_pos_of_neg a0 k, mul_nonneg b0.le (neg_nonneg.2 h')]
    · linarith [mul_neg_of_pos_of_neg b0 k, mul_nonneg a0.le (neg_nonneg.2 h)]
  have s0 : ∀ {m y : ℝ³}, ⟪m, y - M⟫ = ⟪m, y - x 0⟫ + ⟪m, x 0 - M⟫ := fun {m y} => by rw [← inner_add_right, sub_add_sub_cancel]
  obtain ⟨lam, mu, α, β, C, eq, ek, dp⟩ := quadrilateral (n := x 2 - x 3) (d := x 0 - M) (p := x 5 - M) (q := x 6 - M) (k := K - M) (F := U 2) (G := V 2) (F' := U 0) (G' := V 0)
    (sub_ne_zero.2 (H.hx.ne (by decide))) (nm _ (by simp)) (nm _ W.p5) (nm _ W.p6) (nm _ (by rw [vK]; exact abn))
    (on W.a2 2 3) ((eq2 (on W.a2 2 3)).trans (on W.a2 5 2)) (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (off W.a2 0 2)) (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (off W.a2 6 2))
    (lt_of_eq_of_lt (eq2 (on W.a2 2 3)) (neg (off W.a2 1 2).le (off W.a2 4 2).le (.inl (off W.a2 1 2))))
    ((eq2 (on W.b2 2 3)).trans (on W.b2 6 2)) (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (off W.b2 0 2)) (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (off W.b2 5 2))
    (lt_of_eq_of_lt (eq2 (on W.b2 2 3)) (neg (off W.b2 1 2).le (off W.b2 4 2).le (.inl (off W.b2 1 2))))
    (pos (off' W.a0 0 2) (off' W.a0 0 3)) (by rw [s0, on W.a0 5 0, zero_add]) (by rw [s0]; linarith [off W.a0 6 0]) (by rw [s0]; linarith [neg (on W.a0 1 0).le (off W.a0 4 0).le (.inr (off W.a0 4 0))])
    (pos (off' W.b0 0 2) (off' W.b0 0 3)) (by rw [s0, on W.b0 6 0, zero_add]) (by rw [s0]; linarith [neg (on W.b0 1 0).le (off W.b0 4 0).le (.inr (off W.b0 4 0))])
  have m2 : ∀ y, ⟪x 2 - x 3, y - x 0⟫ = 0 → ⟪x 0 - y, x 2 - y⟫ = ⟪y - M, y - M⟫ - ⟪x 0 - M, y - M⟫ := fun y h => by
    have e1 : x 2 - y = -(y - M) + t • (x 2 - x 3) := by rw [hM]; module
    have e2 : x 0 - y = (x 0 - M) - (y - M) := by abel
    have h' : ⟪x 0 - y, x 2 - x 3⟫ = 0 := by rw [← neg_sub, inner_neg_left, real_inner_comm, h, neg_zero]
    rw [e1, inner_add_right, real_inner_smul_right, h', e2, inner_neg_right, inner_sub_left]; ring
  have P : ⟪x 5 - M, x 5 - M⟫ ≤ ⟪x 0 - M, x 5 - M⟫ := by have := m2 _ W.p5; linarith
  have Q : ⟪x 6 - M, x 6 - M⟫ ≤ ⟪x 0 - M, x 6 - M⟫ := by have := m2 _ W.p6; linarith
  rw [eq] at Q
  have p0 : x 5 - M ≠ 0 := fun h => by
    have := pos (off' W.a0 5 2) (off' W.a0 5 3)
    rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  -- the ring views
  have view : ∀ r ∈ Set.Ioo (max 0 (mu - 1)) (min lam mu), (∀ i, 0 < ⟪U i, lam • (x 5 - M) - r • (x 0 - M)⟫ ∧ ⟪V i, lam • (x 5 - M) - r • (x 0 - M)⟫ < 0) := by
    rintro r ⟨r1, r2⟩ i
    obtain ⟨r3, r4⟩ := max_lt_iff.1 r1
    obtain ⟨r5, r6⟩ := lt_min_iff.1 r2
    have e1 : lam • (x 5 - M) - r • (x 0 - M) = r • (x 5 - x 0) + (lam - r) • (x 5 - M) := by module
    have e2 : lam • (x 5 - M) - r • (x 0 - M) = -((mu - r) • (x 6 - x 0) + (1 - mu + r) • (x 6 - M)) := by
      have : x 6 - x 0 = (mu • (x 0 - M) - lam • (x 5 - M)) - (x 0 - M) := by rw [← eq]; abel
      rw [this, eq]; module
    constructor
    · rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have c1 : 0 < lam - r := by linarith
      fin_cases i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg r3.le (on W.a0 5 0).ge) (mul_pos c1 (pos (off' W.a0 5 2) (off' W.a0 5 3)))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a1 5 0)) (mul_nonneg c1.le (nneg (on W.a1 5 2).ge (off' W.a1 5 3).le))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a2 5 0)) (mul_nonneg c1.le (nneg (on W.a2 5 2).ge (on W.a2 5 3).ge))
      · exact add_pos_of_pos_of_nonneg (mul_pos r3 (off' W.a3 5 0)) (mul_nonneg c1.le (nneg (off' W.a3 5 2).le (on W.a3 5 3).ge))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg r3.le (on W.a4 5 0).ge) (mul_pos c1 (pos (off' W.a4 5 2) (off' W.a4 5 3)))
    · rw [e2, inner_neg_right, neg_lt_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have c1 : 0 < mu - r := by linarith
      have c2 : 0 < 1 - mu + r := by linarith
      fin_cases i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg c1.le (on W.b0 6 0).ge) (mul_pos c2 (pos (off' W.b0 6 2) (off' W.b0 6 3)))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b1 6 0)) (mul_nonneg c2.le (nneg (on W.b1 6 2).ge (off' W.b1 6 3).le))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b2 6 0)) (mul_nonneg c2.le (nneg (on W.b2 6 2).ge (on W.b2 6 3).ge))
      · exact add_pos_of_pos_of_nonneg (mul_pos c1 (off' W.b3 6 0)) (mul_nonneg c2.le (nneg (off' W.b3 6 2).le (on W.b3 6 3).ge))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg c1.le (on W.b4 6 0).ge) (mul_pos c2 (pos (off' W.b4 6 2) (off' W.b4 6 3)))
  have flat : ∀ r : ℝ, ⟪x 2 - x 3, lam • (x 5 - M) - r • (x 0 - M)⟫ = 0 := fun r => by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, nm _ W.p5, nm _ (by simp), mul_zero, mul_zero, sub_zero]
  -- the heights of `K`
  have k0 : ∀ u : ℝ³, ⟪u, K - M⟫ - ⟪u, x 0 - M⟫ = a * (⟪x 1, u⟫ - ⟪x 0, u⟫) + b * (⟪x 4, u⟫ - ⟪x 0, u⟫) := fun u => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right, vK, inner_sub_right, inner_sub_right]; simp only [real_inner_comm]
  have k2 : ∀ u : ℝ³, ⟪x 2 - x 3, u⟫ = 0 → ⟪u, K - M⟫ = a * (⟪x 1, u⟫ - ⟪x 2, u⟫) + b * (⟪x 4, u⟫ - ⟪x 2, u⟫) := fun u h => by
    rw [eq2 (by rw [real_inner_comm]; exact h), vK, inner_sub_right, inner_sub_right]; simp only [real_inner_comm]
  rcases same_case H hL isPreconnected_Ioo (f := fun r => lam • (x 5 - M) - r • (x 0 - M)) (by fun_prop) view (fun r _ => flat r) with h | h
  · refine low_false C dp p0 P Q fun r r1 r2 r3 r4 => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h r ⟨max_lt r1 r2, lt_min r3 r4⟩
    rw [← ek]
    constructor
    · rw [k2 _ (flat r)]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c3), mul_nonneg b0.le (sub_nonneg.2 c4)]
    · rw [← sub_nonpos, k0]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c1), mul_nonneg b0.le (sub_nonneg.2 c2)]
  · refine high_false C dp p0 P Q fun r r1 r2 r3 r4 => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h r ⟨max_lt r1 r2, lt_min r3 r4⟩
    rw [← ek]
    constructor
    · rw [k2 _ (flat r)]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c3), mul_nonneg b0.le (sub_nonneg.2 c4)]
    · rw [← sub_nonneg, k0]
      linarith [mul_nonneg a0.le (sub_nonneg.2 c1), mul_nonneg b0.le (sub_nonneg.2 c2)]

/-- The theorem for one solid. -/
theorem Along.isLocallyRupert (W : Along x U V) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨h5, h6⟩ := W.perpendicular hL
  exact hL (Perp.isLocallyRupert ⟨W, h5, h6⟩)

theorem _root_.MinimalityExtra.bipyramidWithASideAcrossAPlaneIsLocallyRupert : BipyramidWithASideAcrossAPlaneIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l0 k4 l4 f A
  exact Along.isLocallyRupert (PerpendicularSide.Along.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l0, k4, l4, f⟩ A)

/-! ### The regular bipyramid -/

/-- The regular pentagon with circumradius `1`, and the apexes. `C`, `S` are the cosine and the sine of 36 degrees, and `C - 1 / 2`, `s` those of 72 degrees. -/
noncomputable def reg (C S s h k : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[C - 1 / 2, s, 0], !₂[-C, S, 0], !₂[-C, -S, 0], !₂[C - 1 / 2, -s, 0], !₂[0, 0, h], !₂[0, 0, -k]]

/-- The outer normals at an apex of height `1 / t`. (`t` is negative for the lower apex.) -/
noncomputable def nor (C S s t : ℝ) : Fin 5 → ℝ³ :=
  ![!₂[C, S, C * t], !₂[1 / 2 - C, s, C * t], !₂[-1, 0, C * t], !₂[1 / 2 - C, -s, C * t], !₂[C, -S, C * t]]

/-- The products of a normal with the vertices of the pentagon and the apexes give the face. -/
theorem reg_face {C S s h k a b c : ℝ} {T : Finset (Fin 7)} (H : ∀ j : Fin 7, (j ∈ T → (![a, a * (C - 1 / 2) + b * s, -(a * C) + b * S, -(a * C) - b * S, a * (C - 1 / 2) - b * s, c * h, -(c * k)] : Fin 7 → ℝ) j = C) ∧
    (j ∉ T → (![a, a * (C - 1 / 2) + b * s, -(a * C) + b * S, -(a * C) - b * S, a * (C - 1 / 2) - b * s, c * h, -(c * k)] : Fin 7 → ℝ) j < C)) : IsOuterNormal (reg C S s h k) T !₂[a, b, c] := by
  refine outer_of C fun j => ?_
  have e : ⟪(!₂[a, b, c] : ℝ³), reg C S s h k j⟫ = (![a, a * (C - 1 / 2) + b * s, -(a * C) + b * S, -(a * C) - b * S, a * (C - 1 / 2) - b * s, c * h, -(c * k)] : Fin 7 → ℝ) j := by
    fin_cases j <;> simp [reg, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  rw [e]; exact H j

local macro "table" : tactic => `(tactic| (intro j; fin_cases j <;> constructor <;> intro hj <;> first | exact absurd hj (by decide) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)))

/-- The faces at the upper apex. -/
theorem reg_up {C S s h k : ℝ} (hC : 4 * (C * C) = 2 * C + 1) (C0 : 1 / 2 < C) (hS : S * S = 1 - C * C) (hs : s * s = 1 - (C - 1 / 2) * (C - 1 / 2)) (hSs : S * s = C - 1 / 4) (h0 : 0 < h) (k0 : 0 < k) (C1 : C < 1) :
    IsOuterNormal (reg C S s h k) {0, 1, 5} (nor C S s h⁻¹ 0) ∧ IsOuterNormal (reg C S s h k) {1, 2, 5} (nor C S s h⁻¹ 1) ∧ IsOuterNormal (reg C S s h k) {2, 3, 5} (nor C S s h⁻¹ 2) ∧ IsOuterNormal (reg C S s h k) {3, 4, 5} (nor C S s h⁻¹ 3) ∧ IsOuterNormal (reg C S s h k) {0, 4, 5} (nor C S s h⁻¹ 4) := by
  have hh : C * h⁻¹ * h = C := by field_simp
  have p1 : 0 < C * h⁻¹ * k := by positivity
  exact ⟨reg_face (by table), reg_face (by table), reg_face (by table), reg_face (by table), reg_face (by table)⟩

/-- The faces at the lower apex. -/
theorem reg_down {C S s h k : ℝ} (hC : 4 * (C * C) = 2 * C + 1) (C0 : 1 / 2 < C) (hS : S * S = 1 - C * C) (hs : s * s = 1 - (C - 1 / 2) * (C - 1 / 2)) (hSs : S * s = C - 1 / 4) (h0 : 0 < h) (k0 : 0 < k) (C1 : C < 1) :
    IsOuterNormal (reg C S s h k) {0, 1, 6} (nor C S s (-k⁻¹) 0) ∧ IsOuterNormal (reg C S s h k) {1, 2, 6} (nor C S s (-k⁻¹) 1) ∧ IsOuterNormal (reg C S s h k) {2, 3, 6} (nor C S s (-k⁻¹) 2) ∧ IsOuterNormal (reg C S s h k) {3, 4, 6} (nor C S s (-k⁻¹) 3) ∧ IsOuterNormal (reg C S s h k) {0, 4, 6} (nor C S s (-k⁻¹) 4) := by
  have hh : C * k⁻¹ * k = C := by field_simp
  have p1 : 0 < C * k⁻¹ * h := by positivity
  exact ⟨reg_face (by table), reg_face (by table), reg_face (by table), reg_face (by table), reg_face (by table)⟩

theorem reg_along {C S s h k : ℝ} (hC : 4 * (C * C) = 2 * C + 1) (C0 : 1 / 2 < C) (S0 : 0 < S) (hS : S * S = 1 - C * C) (hs : s * s = 1 - (C - 1 / 2) * (C - 1 / 2)) (hSs : S * s = C - 1 / 4) (h0 : 0 < h) (k0 : 0 < k) :
    Along (reg C S s h k) (nor C S s h⁻¹) (nor C S s (-k⁻¹)) := by
  have C1 : C < 1 := by nlinarith
  obtain ⟨a0, a1, a2, a3, a4⟩ := reg_up hC C0 hS hs hSs h0 k0 C1
  obtain ⟨b0, b1, b2, b3, b4⟩ := reg_down hC C0 hS hs hSs h0 k0 C1
  refine ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [reg, nor, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals first | positivity | nlinarith [mul_pos S0 S0, mul_pos (mul_pos S0 S0) (mul_pos (add_pos h0 k0) (add_pos h0 k0))]

theorem _root_.MinimalityExtra.regularPentagonalBipyramidIsLocallyRupert : RegularPentagonalBipyramidIsLocallyRupert := by
  intro h k h0 k0 p A
  obtain ⟨C, eC⟩ : ∃ C, C = Real.cos (Real.pi / 5) := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S, S = Real.sin (Real.pi / 5) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [eS]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have r5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have C' : C = (1 + √5) / 4 := by rw [eC, Real.cos_pi_div_five]
  have hC : 4 * (C * C) = 2 * C + 1 := by rw [C']; linear_combination r5 / 4
  have C0 : 1 / 2 < C := by
    have : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [C']; linarith
  have hS : S * S = 1 - C * C := by rw [eS, eC]; linear_combination Real.sin_sq_add_cos_sq (Real.pi / 5)
  have c2 : Real.cos (2 * (Real.pi / 5)) = C - 1 / 2 := by rw [Real.cos_two_mul, ← eC]; linear_combination hC / 2
  have s2 : Real.sin (2 * (Real.pi / 5)) = 2 * S * C := by rw [Real.sin_two_mul, ← eC, ← eS]
  have e : (![p 0, p 1, p 2, p 3, p 4, !₂[0, 0, h], !₂[0, 0, -k]] : Fin 7 → ℝ³) = reg C S (2 * S * C) h k := by
    have q0 : p 0 = !₂[1, 0, 0] := by simp [p]
    have q1 : p 1 = !₂[C - 1 / 2, 2 * S * C, 0] := by
      simp only [p]; rw [show 2 * Real.pi * (((1 : Fin 5) : ℕ) : ℝ) / 5 = 2 * (Real.pi / 5) by simp; ring, c2, s2]
    have q2 : p 2 = !₂[-C, S, 0] := by
      simp only [p]; rw [show 2 * Real.pi * (((2 : Fin 5) : ℕ) : ℝ) / 5 = Real.pi - Real.pi / 5 by simp; ring, Real.cos_pi_sub, Real.sin_pi_sub, eC, eS]
    have q3 : p 3 = !₂[-C, -S, 0] := by
      simp only [p]; rw [show 2 * Real.pi * (((3 : Fin 5) : ℕ) : ℝ) / 5 = Real.pi / 5 + Real.pi by simp; ring, Real.cos_add_pi, Real.sin_add_pi, eC, eS]
    have q4 : p 4 = !₂[C - 1 / 2, -(2 * S * C), 0] := by
      simp only [p]; rw [show 2 * Real.pi * (((4 : Fin 5) : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * (Real.pi / 5) by simp; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, c2, s2]
    rw [q0, q1, q2, q3, q4]; rfl
  rw [e]
  refine Along.isLocallyRupert (PerpendicularSide.Along.map (reg_along hC C0 S0 hS ?_ ?_ h0 k0) A)
  · linear_combination 4 * (C * C) * hS - (C * C + C / 2 - 3 / 4) * hC
  · linear_combination 2 * C * hS - (C / 2 + 1 / 4) * hC

end MinimalityExtra.SectionOfABipyramid
