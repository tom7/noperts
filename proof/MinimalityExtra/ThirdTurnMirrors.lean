module

public import MinimalityExtra.SevenVertexSymmetries
public import MinimalityExtra.TwistedSeptopertSlide
public import MinimalityExtra.ThreefoldNormalForm
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A nopert with seven vertices and a third of a turn has mirrors

By `symmetricSevenVertexNopertIsCappedOctahedron` the solid is an octahedron with one cap. A symmetry fixes the tip `a` of the cap and permutes
its neighbors `p 0`, `p 1`, `p 2`, and the opposite vertices `q 0`, `q 1`, `q 2` in the same way (`exists_perm_opposite`). If its square is not the
identity, then it, or its square, is the turn `0 → 1 → 2 → 0` (`exists_turn`).

`exists_frame` gives orthonormal coordinates with the origin `a` and the third axis along the axis of the turn, such that the triangle `p` has the
circumradius `ρ` and is at the height `-h ρ`. In these coordinates, the faces say three things about `q 0` (`face_apex`, `face_base`,
`face_side`): It is below the plane `a`, `p 1`, `p 2`. It is lower than the triangle `p`. And in the projection along the axis, the angle between
`q 0` and the direction opposite to `p 0` is less than 60 degrees. These are the hypotheses of
`twistedSeptopertIsLocallyRupert`, except that the angle is not zero. So the angle is zero. Then `q 0` is a
combination of `p 0` and the sum of the `p k`, and the mirrors of the triangle `p` are mirrors of the solid (`exists_isometry`).
-/

@[expose] public section

namespace MinimalityExtra.ThirdTurnMirrors

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.SymmetricTricapped MinimalityExtra.SevenVertexSymmetries

variable {x : Fin 7 → ℝ³}

/-! ### The action on the vertices -/

/-- The vertex opposite to `nb i`. -/
def op (i : Fin 3) : Fin 7 := ![3, 4, 5] i

/-- A symmetry fixes the tip of the cap and permutes the three pairs of opposite vertices. -/
theorem exists_perm_opposite (H : ∀ f ∈ ofs, Face x f) (hinj : Function.Injective x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ i, ∃ j, g (x i) = x j) :
    g (x 6) = x 6 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, g (x (nb i)) = x (nb (σ i)) ∧ g (x (op i)) = x (op (σ i)) := by
  obtain ⟨h6, σ, hσ⟩ := exists_perm H hinj g hg
  refine ⟨h6, σ, fun i => ⟨hσ i, ?_⟩⟩
  obtain ⟨j, hj⟩ := hg (op i)
  have hO : O j (nb (σ i)) := by
    by_contra h'
    obtain ⟨φ, h1, h2, h3, k, hk⟩ := edge_of_not_O H h'
    choose s hs using hg
    have sinj : Function.Injective s := fun i j h => hinj (g.injective (by rw [hs, hs, h]))
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 sinj) k
    have h0 : ∀ i, O (op i) (nb i) := by decide
    refine not_edge_of_O H (h0 i) ⟨φ.comp g.toAffineMap, fun k => ?_, ?_, ?_, l, ?_⟩
    · change φ (g (x k)) ≤ 0
      rw [hs]; exact h1 _
    · change φ (g _) = 0
      rw [hj, h2]
    · change φ (g _) = 0
      rw [hσ, h3]
    · change φ (g (x l)) < 0
      rw [hs]; exact hk
  have key : ∀ (j : Fin 7) (m : Fin 3), O j (nb m) → j = op m := by decide
  rw [hj, key _ _ hO]

/-- If the square of a symmetry moves a vertex, there is a symmetry that turns the three pairs of opposite vertices. -/
theorem exists_turn (H : ∀ f ∈ ofs, Face x f) (hinj : Function.Injective x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ i, ∃ j, g (x i) = x j) (h2 : ∃ i, g (g (x i)) ≠ x i) :
    ∃ G : ℝ³ →ᵃⁱ[ℝ] ℝ³, G (x 6) = x 6 ∧ ∀ i, G (x (nb i)) = x (nb (i + 1)) ∧ G (x (op i)) = x (op (i + 1)) := by
  obtain ⟨h6, σ, hσ⟩ := exists_perm_opposite H hinj g hg
  have key : ∀ σ : Equiv.Perm (Fin 3), (∀ i, σ (σ i) = i) ∨ (∀ i, σ i = i + 1) ∨ ∀ i, σ (σ i) = i + 1 := by decide
  rcases key σ with h | h | h
  · obtain ⟨i, hi⟩ := h2
    have := ext_cap H (f := g.toAffineMap.comp g.toAffineMap) (g := AffineMap.id ℝ ℝ³)
      (by change g (g (x 6)) = x 6; rw [h6, h6])
      fun i => by change g (g (x (nb i))) = x (nb i); rw [(hσ _).1, (hσ _).1, h]
    exact absurd (congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => a (x i)) this) hi
  · exact ⟨g, h6, fun i => by rw [(hσ i).1, (hσ i).2, h]; exact ⟨rfl, rfl⟩⟩
  · refine ⟨g.comp g, by change g (g (x 6)) = x 6; rw [h6, h6], fun i => ?_⟩
    change g (g _) = _ ∧ g (g _) = _
    rw [(hσ i).1, (hσ i).2, (hσ _).1, (hσ _).2, h]
    exact ⟨rfl, rfl⟩

/-! ### Coordinates -/

/-- The three edges at the tip of the cap are linearly independent. -/
theorem linearIndependent_cap (H : ∀ f ∈ ofs, Face x f) : LinearIndependent ℝ fun i : Fin 3 => x (nb i) - x 6 := by
  obtain ⟨φ₁, h1⟩ := H {0, 1, 6} (by decide)
  obtain ⟨φ₂, h2⟩ := H {1, 2, 6} (by decide)
  obtain ⟨φ₃, h3⟩ := H {0, 2, 6} (by decide)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have E : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, c 0 * (φ (x 0) - φ (x 6)) + c 1 * (φ (x 1) - φ (x 6)) + c 2 * (φ (x 2) - φ (x 6)) = 0 := fun φ => by
    have := congrArg φ.linear hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, SymmetricBipyramid.lin_sub] at this
    exact this
  have g1 := E φ₁
  have g2 := E φ₂
  have g3 := E φ₃
  rw [(h1 0).1 (by decide), (h1 1).1 (by decide), (h1 6).1 (by decide)] at g1
  rw [(h2 1).1 (by decide), (h2 2).1 (by decide), (h2 6).1 (by decide)] at g2
  rw [(h3 0).1 (by decide), (h3 2).1 (by decide), (h3 6).1 (by decide)] at g3
  intro i; fin_cases i
  · exact (mul_eq_zero.1 (by linarith : c 0 * φ₂ (x 0) = 0)).resolve_right ((h2 0).2 (by decide)).ne
  · exact (mul_eq_zero.1 (by linarith : c 1 * φ₃ (x 1) = 0)).resolve_right ((h3 1).2 (by decide)).ne
  · exact (mul_eq_zero.1 (by linarith : c 2 * φ₁ (x 2) = 0)).resolve_right ((h1 2).2 (by decide)).ne

/-- A third of a turn about the third axis. -/
noncomputable def rot (y : ℝ³) : ℝ³ := !₂[-(1 / 2) * y 0 - √3 / 2 * y 1, √3 / 2 * y 0 - 1 / 2 * y 1, y 2]

theorem s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- Coordinates for an isometry `L` that turns the edges `P 0`, `P 1`, `P 2` of a corner at the origin. -/
theorem exists_frame {P : Fin 3 → ℝ³} (li : LinearIndependent ℝ P) {L : ℝ³ →ₗᵢ[ℝ] ℝ³} (hL : ∀ i, L (P i) = P (i + 1)) :
    ∃ (ρ h : ℝ) (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³), 0 < ρ ∧ 0 < h ∧ P 0 = ρ • Φ !₂[1, 0, -h] ∧ P 1 = ρ • Φ !₂[-(1 / 2), √3 / 2, -h] ∧
      P 2 = ρ • Φ !₂[-(1 / 2), -(√3 / 2), -h] ∧ ∀ y, L (Φ y) = Φ (rot y) := by
  have L0 : L (P 0) = P 1 := hL 0
  have L1 : L (P 1) = P 2 := hL 1
  have L2 : L (P 2) = P 0 := hL 2
  obtain ⟨n, hn⟩ : ∃ n, ⟪P 0, P 0⟫ = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, ⟪P 0, P 1⟫ = m := ⟨_, rfl⟩
  have n1 : ⟪P 1, P 1⟫ = n := by rw [← L0, L.inner_map_map, hn]
  have n2 : ⟪P 2, P 2⟫ = n := by rw [← L1, L.inner_map_map, n1]
  have m1 : ⟪P 1, P 2⟫ = m := by rw [← hm, ← L.inner_map_map (P 0), L0, L1]
  have m2 : ⟪P 2, P 0⟫ = m := by rw [← m1, ← L.inner_map_map (P 1), L1, L2]
  have hm' : ⟪P 1, P 0⟫ = m := by rw [real_inner_comm, hm]
  have m1' : ⟪P 2, P 1⟫ = m := by rw [real_inner_comm, m1]
  have m2' : ⟪P 0, P 2⟫ = m := by rw [real_inner_comm, m2]
  have hd : 0 < n - m := by
    have h0 : P 0 - P 1 ≠ 0 := sub_ne_zero.2 (li.injective.ne (by decide))
    have h1 := real_inner_self_pos.2 h0
    simp only [inner_sub_left, inner_sub_right, hn, hm, n1, hm'] at h1
    linarith
  have hS : 0 < n + 2 * m := by
    have h0 : P 0 + P 1 + P 2 ≠ 0 := by
      intro h
      have := Fintype.linearIndependent_iff.1 li (fun _ => 1) (by rw [Fin.sum_univ_three]; simpa using h) 0
      norm_num at this
    have h1 := real_inner_self_pos.2 h0
    simp only [inner_add_left, inner_add_right, hn, hm, n1, n2, m1, m2, hm', m1', m2'] at h1
    linarith
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 3 * ρ ^ 2 = 2 * (n - m) :=
    ⟨√(2 * (n - m) / 3), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]; ring⟩
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 2 = 3 * (n + 2 * m) :=
    ⟨√(3 * (n + 2 * m)), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]⟩
  have hs := s3
  set u : ℝ³ := (ρ⁻¹ / 3) • ((2 : ℝ) • P 0 - P 1 - P 2) with hu
  set v : ℝ³ := (ρ⁻¹ * (√3 / 3)) • (P 1 - P 2) with hv
  set e : ℝ³ := (-τ⁻¹) • (P 0 + P 1 + P 2) with he
  have huu : ⟪u, u⟫ = 1 := by
    simp only [hu, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn, hm, n1, n2, m1, m2, hm', m1', m2']
    field_simp
    linear_combination (-3) * hρ2
  have hvv : ⟪v, v⟫ = 1 := by
    simp only [hv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, n1, n2, m1, m1']
    field_simp
    linear_combination 2 * (n - m) * hs - 3 * hρ2
  have hee : ⟪e, e⟫ = 1 := by
    simp only [he, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hn, hm, n1, n2, m1, m2, hm', m1', m2']
    field_simp
    linear_combination -hτ2
  have huv : ⟪u, v⟫ = 0 := by
    simp only [hu, hv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hm, n1, n2, m1, m1', m2']
    ring
  have hue : ⟪u, e⟫ = 0 := by
    simp only [hu, he, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hn, hm, n1, n2, m1, m2, hm', m1', m2']
    ring
  have hve : ⟪v, e⟫ = 0 := by
    simp only [hv, he, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, n1, n2, m1, m2, hm', m1']
    ring
  clear_value u v e
  have on : Orthonormal ℝ ![u, v, e] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    exacts [huu.trans (ite_eq_left rfl).symm, huv.trans (ite_eq_right (by decide)).symm, hue.trans (ite_eq_right (by decide)).symm,
      ((real_inner_comm _ _).trans huv).trans (ite_eq_right (by decide)).symm, hvv.trans (ite_eq_left rfl).symm, hve.trans (ite_eq_right (by decide)).symm,
      ((real_inner_comm _ _).trans hue).trans (ite_eq_right (by decide)).symm, ((real_inner_comm _ _).trans hve).trans (ite_eq_right (by decide)).symm,
      hee.trans (ite_eq_left rfl).symm]
  let b : OrthonormalBasis (Fin 3) ℝ ℝ³ := OrthonormalBasis.mk on (on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hΦ : ∀ y : ℝ³, b.repr.symm y = y 0 • u + y 1 • v + y 2 • e := by
    intro y
    rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_three]
    simp [b]
  have r0 : ρ ≠ 0 := hρ.ne'
  have t0 : τ ≠ 0 := hτ.ne'
  have cu : ρ • u = (1 / 3 : ℝ) • ((2 : ℝ) • P 0 - P 1 - P 2) := by
    rw [hu, smul_smul]; congr 1; field_simp
  have cv : (ρ * (√3 / 2)) • v = (1 / 2 : ℝ) • (P 1 - P 2) := by
    rw [hv, smul_smul]; congr 1; field_simp; linear_combination hs
  have ce : (ρ * (-(τ / (3 * ρ)))) • e = (1 / 3 : ℝ) • (P 0 + P 1 + P 2) := by
    rw [he, smul_smul]; congr 1; field_simp
  have Lu : L u = (-(1 / 2) : ℝ) • u + (√3 / 2) • v := by
    simp only [hu, hv, map_smul, map_sub, L0, L1, L2, smul_smul]
    rw [show √3 / 2 * (ρ⁻¹ * (√3 / 3)) = ρ⁻¹ / 2 by linear_combination ρ⁻¹ / 6 * hs]
    module
  have Lv : L v = (-(√3 / 2) : ℝ) • u + (-(1 / 2) : ℝ) • v := by
    simp only [hu, hv, map_smul, map_sub, L1, L2]
    module
  have Le : L e = e := by
    simp only [he, map_smul, map_add, L0, L1, L2]
    module
  refine ⟨ρ, τ / (3 * ρ), b.repr.symm, hρ, by positivity, ?_, ?_, ?_, fun y => ?_⟩
  · rw [hΦ]
    change _ = ρ • ((1 : ℝ) • u + (0 : ℝ) • v + (-(τ / (3 * ρ))) • e)
    rw [smul_add, smul_smul ρ _ e, ce, zero_smul, add_zero, one_smul, cu]
    module
  · rw [hΦ]
    change _ = ρ • ((-(1 / 2) : ℝ) • u + (√3 / 2) • v + (-(τ / (3 * ρ))) • e)
    rw [smul_add, smul_add, smul_smul ρ _ e, ce, smul_smul ρ _ v, cv, smul_comm, cu]
    module
  · rw [hΦ]
    change _ = ρ • ((-(1 / 2) : ℝ) • u + (-(√3 / 2)) • v + (-(τ / (3 * ρ))) • e)
    rw [smul_add, smul_add, smul_smul ρ _ e, ce, neg_smul (√3 / 2) v, smul_neg, smul_smul ρ _ v, cv, smul_comm, cu]
    module
  · rw [hΦ, hΦ, map_add, map_add, map_smul, map_smul, map_smul, Lu, Lv, Le]
    change _ = (-(1 / 2) * y 0 - √3 / 2 * y 1) • u + (√3 / 2 * y 0 - 1 / 2 * y 1) • v + y 2 • e
    module

/-- An affine function in the coordinates of `exists_frame`. -/
theorem exists_coeff (φ : ℝ³ →ᵃ[ℝ] ℝ) (a : ℝ³) (ρ : ℝ) (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    ∃ A B C : ℝ, ∀ y : ℝ³, φ (a + ρ • Φ y) = A * y 0 + B * y 1 + C * y 2 + φ a := by
  let l : ℝ³ →ₗ[ℝ] ℝ := φ.linear.comp Φ.toLinearEquiv.toLinearMap
  refine ⟨ρ * l !₂[1, 0, 0], ρ * l !₂[0, 1, 0], ρ * l !₂[0, 0, 1], fun y => ?_⟩
  have h1 : φ (a + ρ • Φ y) = ρ * l y + φ a := by
    have := φ.map_vadd a (ρ • Φ y)
    rw [vadd_eq_add, vadd_eq_add, add_comm, map_smul] at this
    exact this
  have h2 : y = y 0 • !₂[1, 0, 0] + y 1 • !₂[0, 1, 0] + y 2 • !₂[0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have h3 : l y = y 0 * l !₂[1, 0, 0] + y 1 * l !₂[0, 1, 0] + y 2 * l !₂[0, 0, 1] := by
    conv_lhs => rw [h2]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [h1, h3]; ring

/-! ### What the faces say about `q 0 = (X, Y, Z)` -/

/-- The plane of the apex, `p 1` and `p 2`. -/
theorem face_apex {A B C h X Y Z : ℝ} (hh : 0 < h) (p0 : A * 1 + B * 0 + C * -h < 0) (p1 : A * -(1 / 2) + B * (√3 / 2) + C * -h = 0)
    (p2 : A * -(1 / 2) + B * -(√3 / 2) + C * -h = 0) (q0 : A * X + B * Y + C * Z < 0)
    (q1 : A * (-(1 / 2) * X - √3 / 2 * Y) + B * (√3 / 2 * X - 1 / 2 * Y) + C * Z < 0)
    (q2 : A * (-(1 / 2) * X + √3 / 2 * Y) + B * (-(√3 / 2) * X - 1 / 2 * Y) + C * Z < 0) : 2 * h * -X < -Z ∧ Z < 0 := by
  have hs : 0 < √3 := by positivity
  have hB : B = 0 := by
    have : B * √3 = 0 := by linarith only [p1, p2]
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  subst hB
  have hA : A = -(2 * C * h) := by linarith only [p1]
  have hC : 0 < C := by
    rw [hA] at p0
    by_contra hc
    linarith only [p0, mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hh.le]
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hC.le
    rw [hA] at q0; linarith only [q0]
  · by_contra hz
    linarith only [q0, q1, q2, mul_nonneg hC.le (not_lt.1 hz)]

/-- The plane of the triangle `q`. -/
theorem face_base {A B C D h X Y Z : ℝ} (hZ : Z < 0) (o : D < 0) (p0 : A * 1 + B * 0 + C * -h + D < 0)
    (p1 : A * -(1 / 2) + B * (√3 / 2) + C * -h + D < 0) (p2 : A * -(1 / 2) + B * -(√3 / 2) + C * -h + D < 0)
    (q0 : A * X + B * Y + C * Z + D = 0) (q1 : A * (-(1 / 2) * X - √3 / 2 * Y) + B * (√3 / 2 * X - 1 / 2 * Y) + C * Z + D = 0)
    (q2 : A * (-(1 / 2) * X + √3 / 2 * Y) + B * (-(√3 / 2) * X - 1 / 2 * Y) + C * Z + D = 0) : Z < -h := by
  have e : C * Z = -D := by linarith
  have hC : C < 0 := by
    by_contra hc
    linarith only [o, q0, q1, q2, mul_nonneg (not_lt.1 hc) (neg_nonneg.2 hZ.le)]
  by_contra hz
  linarith only [p0, p1, p2, q0, q1, q2, mul_nonneg (neg_nonneg.2 hC.le) (sub_nonneg.2 (not_lt.1 hz))]

/-- The plane of `p 1`, `p 2` and `q 0`. -/
theorem face_side {A B C D h X Y Z : ℝ} (p0 : A * 1 + B * 0 + C * -h + D < 0)
    (p1 : A * -(1 / 2) + B * (√3 / 2) + C * -h + D = 0) (p2 : A * -(1 / 2) + B * -(√3 / 2) + C * -h + D = 0)
    (q0 : A * X + B * Y + C * Z + D = 0) (q1 : A * (-(1 / 2) * X - √3 / 2 * Y) + B * (√3 / 2 * X - 1 / 2 * Y) + C * Z + D < 0)
    (q2 : A * (-(1 / 2) * X + √3 / 2 * Y) + B * (-(√3 / 2) * X - 1 / 2 * Y) + C * Z + D < 0) :
    X < 0 ∧ Y ^ 2 < 3 * X ^ 2 := by
  have hs : 0 < √3 := by positivity
  have hB : B = 0 := by
    have : B * √3 = 0 := by linarith only [p1, p2]
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  subst hB
  have hA : A < 0 := by linarith only [p0, p1]
  have h1 : 0 < -(3 / 2) * X - √3 / 2 * Y := by
    by_contra hc
    linarith only [q0, q1, mul_nonneg (neg_nonneg.2 hA.le) (neg_nonneg.2 (not_lt.1 hc))]
  have h2 : 0 < -(3 / 2) * X + √3 / 2 * Y := by
    by_contra hc
    linarith only [q0, q2, mul_nonneg (neg_nonneg.2 hA.le) (neg_nonneg.2 (not_lt.1 hc))]
  exact ⟨by linarith only [h1, h2], by nlinarith only [mul_pos h1 h2, s3]⟩

/-! ### The solid with a turned base triangle -/

theorem image_three (f : Fin 3 → ℝ³) : (univ : Finset (Fin 3)).image f = {f 0, f 1, f 2} := by
  ext y; simp [Fin.exists_fin_succ, eq_comm]

/-- `twistedSeptopertIsLocallyRupert` for a vertex `(X, Y, -k)` in place of the angle. -/
theorem isLocallyRupert_of_turned {h k X Y : ℝ} (h0 : 0 < h) (k0 : 0 < k) (hX : X < 0) (hY : Y ≠ 0) (hXY : Y ^ 2 < 3 * X ^ 2)
    (hf : 2 * h * -X < h + k) :
    IsLocallyRupert {!₂[0, 0, h], !₂[1, 0, 0], !₂[-(1 / 2), √3 / 2, 0], !₂[-(1 / 2), -(√3 / 2), 0], !₂[X, Y, -k],
      !₂[-(1 / 2) * X - √3 / 2 * Y, √3 / 2 * X - 1 / 2 * Y, -k],
      !₂[-(1 / 2) * X + √3 / 2 * Y, -(√3 / 2) * X - 1 / 2 * Y, -k]} := by
  set z : ℂ := ⟨-X, -Y⟩ with hz
  have hz0 : z ≠ 0 := fun h => hY (by simpa [hz] using congrArg Complex.im h)
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : ‖z‖ * Real.cos z.arg = -X := Complex.norm_mul_cos_arg z
  have hsn : ‖z‖ * Real.sin z.arg = -Y := Complex.norm_mul_sin_arg z
  have ha : 0 < |z.arg| := by
    refine abs_pos.2 fun h => hY ?_
    rw [h, Real.sin_zero] at hsn; linarith
  have ha' : |z.arg| < Real.pi / 3 := by
    by_contra hcon
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi z) (not_lt.1 hcon)
    rw [Real.cos_abs, Real.cos_pi_div_three] at h1
    have h2 : -X ≤ ‖z‖ * (1 / 2) := by rw [← hc]; exact mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : ‖z‖ ^ 2 = X ^ 2 + Y ^ 2 := by
      linear_combination (-‖z‖ ^ 2) * Real.sin_sq_add_cos_sq z.arg + (‖z‖ * Real.cos z.arg - X) * hc + (‖z‖ * Real.sin z.arg - Y) * hsn
    nlinarith only [hX, hXY, hr, hc, h1, h2, h3]
  have key := twistedSeptopertIsLocallyRupert ‖z‖ h k z.arg hr h0 k0 ha ha' (by rw [hc]; exact hf)
  rw [image_three, image_three] at key
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have s2 : Real.sin (2 * Real.pi * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have C : ∀ θ, ‖z‖ * Real.cos (Real.pi + z.arg + θ) = X * Real.cos θ - Y * Real.sin θ := fun θ => by
    rw [show Real.pi + z.arg + θ = z.arg + θ + Real.pi by ring, Real.cos_add_pi, Real.cos_add]
    linear_combination (-Real.cos θ) * hc + Real.sin θ * hsn
  have S : ∀ θ, ‖z‖ * Real.sin (Real.pi + z.arg + θ) = Y * Real.cos θ + X * Real.sin θ := fun θ => by
    rw [show Real.pi + z.arg + θ = z.arg + θ + Real.pi by ring, Real.sin_add_pi, Real.sin_add]
    linear_combination (-Real.cos θ) * hsn - Real.sin θ * hc
  simp only [C, S] at key
  norm_num [c1, s1, c2, s2] at key
  convert key using 1
  ext y
  simp only [mem_insert, mem_singleton]
  ring_nf
  clear * -; tauto

/-! ### Mirrors -/

/-- If the base triangle is not turned, every permutation of the indices comes from an isometry. -/
theorem exists_isometry {a : ℝ³} {p q : Fin 3 → ℝ³} {L : ℝ³ →ₗᵢ[ℝ] ℝ³} (hL : ∀ i, L (p i - a) = p (i + 1) - a)
    (hLq : ∀ i, L (q i - a) = q (i + 1) - a) {l m : ℝ}
    (q0 : q 0 - a = l • ((p 0 - a) + (p 1 - a) + (p 2 - a)) + m • (p 0 - a)) (π : Equiv.Perm (Fin 3)) :
    ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k) := by
  have hq : ∀ i, q i - a = l • ((p 0 - a) + (p 1 - a) + (p 2 - a)) + m • (p i - a) := by
    have t0 : L (p 0 - a) = p 1 - a := hL 0
    have t1 : L (p 1 - a) = p 2 - a := hL 1
    have t2 : L (p 2 - a) = p 0 - a := hL 2
    have step : ∀ i, q i - a = l • ((p 0 - a) + (p 1 - a) + (p 2 - a)) + m • (p i - a) →
        q (i + 1) - a = l • ((p 0 - a) + (p 1 - a) + (p 2 - a)) + m • (p (i + 1) - a) := by
      intro i hi
      rw [← hLq, hi, map_add, map_smul, map_smul, hL, map_add, map_add, t0, t1, t2]
      module
    intro i; fin_cases i
    exacts [q0, step 0 q0, step 1 (step 0 q0)]
  -- the linear part
  obtain ⟨N, hN⟩ : ∃ N : ℝ³ →ₗᵢ[ℝ] ℝ³, ∀ k, N (p k - a) = p (π k) - a := by
    have n1 : ‖p 1 - a‖ = ‖p 2 - a‖ := by rw [← L.norm_map (p 1 - a), hL]; rfl
    have i1 : ⟪p 0 - a, p 1 - a⟫ = ⟪p 0 - a, p 2 - a⟫ := by
      rw [← L.inner_map_map (p 0 - a) (p 2 - a), hL, hL, real_inner_comm]; rfl
    let M : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (ℝ ∙ ((p 1 - a) - (p 2 - a)))ᗮ.reflection
    have M1 : M (p 1 - a) = p 2 - a := Submodule.reflection_sub n1
    have M2 : M (p 2 - a) = p 1 - a := by rw [← M1]; exact Submodule.reflection_reflection _ _
    have M0 : M (p 0 - a) = p 0 - a := by
      refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, i1, sub_self]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hM : ∀ k, M (p k - a) = p (σ k) - a := by
      intro k; fin_cases k
      exacts [M0, M1, M2]
    have key : ∀ π : Equiv.Perm (Fin 3), (∀ k, π k = k) ∨ (∀ k, π k = k + 1) ∨ (∀ k, π k = k + 1 + 1) ∨
        (∀ k, π k = Equiv.swap 1 2 k) ∨ (∀ k, π k = Equiv.swap 1 2 k + 1) ∨ (∀ k, π k = Equiv.swap 1 2 k + 1 + 1) := by decide
    rcases key π with h | h | h | h | h | h
    · exact ⟨LinearIsometry.id, fun k => by rw [h]; rfl⟩
    · exact ⟨L, fun k => by rw [h, hL]⟩
    · exact ⟨L.comp L, fun k => by rw [h]; change L (L _) = _; rw [hL, hL]⟩
    · exact ⟨M.toLinearIsometry, fun k => by rw [h]; exact hM k⟩
    · exact ⟨L.comp M.toLinearIsometry, fun k => by rw [h]; change L (M _) = _; rw [hM, hL]⟩
    · exact ⟨(L.comp L).comp M.toLinearIsometry, fun k => by rw [h]; change L (L (M _)) = _; rw [hM, hL, hL]⟩
  let E : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := N.toLinearIsometryEquiv rfl
  have hE : ∀ y, E y = N y := fun _ => rfl
  let g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ := AffineIsometryEquiv.mk' (fun y => E (y - a) + a) E a fun y => by simp
  have hg : ∀ y, g y = N (y - a) + a := fun _ => rfl
  have hsum : p (π 0) - a + (p (π 1) - a) + (p (π 2) - a) = p 0 - a + (p 1 - a) + (p 2 - a) := by
    have := Equiv.sum_comp π fun k => p k - a
    rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  refine ⟨g, by rw [hg, sub_self, map_zero, zero_add], fun k => ⟨by rw [hg, hN, sub_add_cancel], ?_⟩⟩
  rw [hg, hq, map_add, map_smul, map_smul, map_add, map_add, hN, hN, hN, hN, hsum, ← hq, sub_add_cancel]

/-! ### The theorem -/

/-- The normal of an affine function. -/
theorem exists_normal (φ : ℝ³ →ᵃ[ℝ] ℝ) : ∃ n : ℝ³, ∀ y z, ⟪n, y - z⟫ = φ y - φ z := by
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm φ.linear.toContinuousLinearMap, fun y z => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact φ.linear_apply_vsub y z

/-- The three kinds of faces of `IsSymmetricSeptopertType`. -/
theorem face_app (H : ∀ f ∈ ofs, Face x f) : ∃ n : ℝ³, ⟪n, x (nb 0) - x 6⟫ = 0 ∧ ⟪n, x (nb 1) - x 6⟫ = 0 ∧ ⟪n, x (nb 2) - x 6⟫ < 0 ∧
    ∀ k, ⟪n, x (op k) - x 6⟫ < 0 := by
  obtain ⟨φ, F⟩ := H {0, 1, 6} (by decide)
  obtain ⟨n, hn⟩ := exists_normal φ
  have h : ∀ i, ⟪n, x i - x 6⟫ = φ (x i) := fun i => by rw [hn, (F 6).1 (by decide), sub_zero]
  refine ⟨n, ?_, ?_, ?_, fun k => ?_⟩ <;> rw [h]
  exacts [(F _).1 (by decide), (F _).1 (by decide), (F _).2 (by decide), (F _).2 (by revert k; decide)]

theorem face_ppq (H : ∀ f ∈ ofs, Face x f) : ∃ n : ℝ³, ⟪n, x (nb 1) - x (nb 0)⟫ = 0 ∧ ⟪n, x (op 2) - x (nb 0)⟫ = 0 ∧
    ⟪n, x 6 - x (nb 0)⟫ < 0 ∧ ⟪n, x (nb 2) - x (nb 0)⟫ < 0 ∧ ⟪n, x (op 0) - x (nb 0)⟫ < 0 ∧ ⟪n, x (op 1) - x (nb 0)⟫ < 0 := by
  obtain ⟨φ, F⟩ := H {0, 1, 5} (by decide)
  obtain ⟨n, hn⟩ := exists_normal φ
  have h : ∀ i, ⟪n, x i - x (nb 0)⟫ = φ (x i) := fun i => by rw [hn, (F (nb 0)).1 (by decide), sub_zero]
  refine ⟨n, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  exacts [(F _).1 (by decide), (F _).1 (by decide), (F _).2 (by decide), (F _).2 (by decide), (F _).2 (by decide), (F _).2 (by decide)]

theorem face_qqq (H : ∀ f ∈ ofs, Face x f) : ∃ n : ℝ³, ⟪n, x (op 1) - x (op 0)⟫ = 0 ∧ ⟪n, x (op 2) - x (op 0)⟫ = 0 ∧
    ⟪n, x 6 - x (op 0)⟫ < 0 ∧ ∀ k, ⟪n, x (nb k) - x (op 0)⟫ < 0 := by
  obtain ⟨φ, F⟩ := H {3, 4, 5} (by decide)
  obtain ⟨n, hn⟩ := exists_normal φ
  have h : ∀ i, ⟪n, x i - x (op 0)⟫ = φ (x i) := fun i => by rw [hn, (F (op 0)).1 (by decide), sub_zero]
  refine ⟨n, ?_, ?_, ?_, fun k => ?_⟩ <;> rw [h]
  exacts [(F _).1 (by decide), (F _).1 (by decide), (F _).2 (by decide), (F _).2 (by revert k; decide)]

theorem image_eq (x : Fin 7 → ℝ³) : univ.image x = {x 6, x 0, x 1, x 2, x 3, x 4, x 5} := by
  ext y; simp [Fin.exists_fin_succ, eq_comm]; tauto

/-- `q 0` as a combination of the axis and `p 0`. -/
theorem coordinates {h X Z : ℝ} (h0 : h ≠ 0) : (!₂[X, 0, Z] : ℝ³) =
    (-(Z + X * h) / (3 * h)) • (!₂[1, 0, -h] + !₂[-(1 / 2), √3 / 2, -h] + !₂[-(1 / 2), -(√3 / 2), -h]) + X • !₂[1, 0, -h] := by
  ext j; fin_cases j
  · simp; ring
  · simp
  · simp; field_simp; ring

/-- The points `x i` of an octahedron with a cap that has a third of a turn, and is not locally Rupert, have all symmetries of a triangular
pyramid. -/
theorem symmetry_of_turn (H : ∀ f ∈ ofs, Face x f) (hR : ¬ IsLocallyRupert (univ.image x)) {G : ℝ³ →ᵃⁱ[ℝ] ℝ³} (h6 : G (x 6) = x 6)
    (hG : ∀ i, G (x (nb i)) = x (nb (i + 1)) ∧ G (x (op i)) = x (op (i + 1))) (π : Equiv.Perm (Fin 3)) :
    ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g (x 6) = x 6 ∧ ∀ k, g (x (nb k)) = x (nb (π k)) ∧ g (x (op k)) = x (op (π k)) := by
  have hLs : ∀ y, G.linearIsometry (y - x 6) = G y - x 6 := fun y => by
    have := G.map_vsub y (x 6)
    rw [h6] at this; exact this
  have hLp : ∀ i, G.linearIsometry (x (nb i) - x 6) = x (nb (i + 1)) - x 6 := fun i => by rw [hLs, (hG i).1]
  have hLq : ∀ i, G.linearIsometry (x (op i) - x 6) = x (op (i + 1)) - x 6 := fun i => by rw [hLs, (hG i).2]
  obtain ⟨ρ, h, Φ, hρ, h0, e0, e1, e2, hΦ⟩ := exists_frame (linearIndependent_cap H) (L := G.linearIsometry) hLp
  obtain ⟨y, hy⟩ : ∃ y, x 3 - x 6 = ρ • Φ y := ⟨Φ.symm (ρ⁻¹ • (x 3 - x 6)), by
    rw [Φ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩
  have hy1 : x 4 - x 6 = ρ • Φ (rot y) := by rw [← hΦ, ← map_smul, ← hy]; exact (hLq 0).symm
  have hy2 : x 5 - x 6 = ρ • Φ (rot (rot y)) := by rw [← hΦ, ← map_smul, ← hy1]; exact (hLq 1).symm
  obtain ⟨X, Y, Z, rfl⟩ : ∃ X Y Z : ℝ, y = !₂[X, Y, Z] := ⟨y 0, y 1, y 2, by ext i; fin_cases i <;> rfl⟩
  have r1 : rot !₂[X, Y, Z] = !₂[-(1 / 2) * X - √3 / 2 * Y, √3 / 2 * X - 1 / 2 * Y, Z] := rfl
  have r2 : rot (rot !₂[X, Y, Z]) = !₂[-(1 / 2) * X + √3 / 2 * Y, -(√3 / 2) * X - 1 / 2 * Y, Z] := by
    rw [r1]
    ext i; fin_cases i
    · change -(1 / 2) * (-(1 / 2) * X - √3 / 2 * Y) - √3 / 2 * (√3 / 2 * X - 1 / 2 * Y) = -(1 / 2) * X + √3 / 2 * Y
      linear_combination (-X / 4) * s3
    · change √3 / 2 * (-(1 / 2) * X - √3 / 2 * Y) - 1 / 2 * (√3 / 2 * X - 1 / 2 * Y) = -(√3 / 2) * X - 1 / 2 * Y
      linear_combination (-Y / 4) * s3
    · rfl
  rw [r2] at hy2
  rw [r1] at hy1
  -- the values of an affine function at the vertices
  have val : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, ∃ A B C : ℝ, φ (x 0) = A * 1 + B * 0 + C * -h + φ (x 6) ∧
      φ (x 1) = A * -(1 / 2) + B * (√3 / 2) + C * -h + φ (x 6) ∧ φ (x 2) = A * -(1 / 2) + B * -(√3 / 2) + C * -h + φ (x 6) ∧
      φ (x 3) = A * X + B * Y + C * Z + φ (x 6) ∧
      φ (x 4) = A * (-(1 / 2) * X - √3 / 2 * Y) + B * (√3 / 2 * X - 1 / 2 * Y) + C * Z + φ (x 6) ∧
      φ (x 5) = A * (-(1 / 2) * X + √3 / 2 * Y) + B * (-(√3 / 2) * X - 1 / 2 * Y) + C * Z + φ (x 6) := by
    intro φ
    obtain ⟨A, B, C, hABC⟩ := exists_coeff φ (x 6) ρ Φ
    have hv : ∀ i y, x i - x 6 = ρ • Φ y → φ (x i) = A * y 0 + B * y 1 + C * y 2 + φ (x 6) := fun i y h => by
      rw [← hABC, ← h, add_sub_cancel]
    exact ⟨A, B, C, hv 0 _ e0, hv 1 _ e1, hv 2 _ e2, hv 3 _ hy, hv 4 _ hy1, hv 5 _ hy2⟩
  obtain ⟨hf, hZ⟩ : 2 * h * -X < -Z ∧ Z < 0 := by
    obtain ⟨φ, F⟩ := H {1, 2, 6} (by decide)
    obtain ⟨A, B, C, v0, v1, v2, v3, v4, v5⟩ := val φ
    rw [(F 6).1 (by decide), add_zero] at v0 v1 v2 v3 v4 v5
    exact face_apex h0 (v0 ▸ (F 0).2 (by decide)) (v1 ▸ (F 1).1 (by decide)) (v2 ▸ (F 2).1 (by decide)) (v3 ▸ (F 3).2 (by decide))
      (v4 ▸ (F 4).2 (by decide)) (v5 ▸ (F 5).2 (by decide))
  have hk : Z < -h := by
    obtain ⟨φ, F⟩ := H {3, 4, 5} (by decide)
    obtain ⟨A, B, C, v0, v1, v2, v3, v4, v5⟩ := val φ
    exact face_base hZ ((F 6).2 (by decide)) (v0 ▸ (F 0).2 (by decide)) (v1 ▸ (F 1).2 (by decide)) (v2 ▸ (F 2).2 (by decide))
      (v3 ▸ (F 3).1 (by decide)) (v4 ▸ (F 4).1 (by decide)) (v5 ▸ (F 5).1 (by decide))
  obtain ⟨hX, hXY⟩ : X < 0 ∧ Y ^ 2 < 3 * X ^ 2 := by
    obtain ⟨φ, F⟩ := H {1, 2, 3} (by decide)
    obtain ⟨A, B, C, v0, v1, v2, v3, v4, v5⟩ := val φ
    exact face_side (v0 ▸ (F 0).2 (by decide)) (v1 ▸ (F 1).1 (by decide)) (v2 ▸ (F 2).1 (by decide)) (v3 ▸ (F 3).1 (by decide))
      (v4 ▸ (F 4).2 (by decide)) (v5 ▸ (F 5).2 (by decide))
  have hY : Y = 0 := by
    by_contra hY
    have h1 := ThreefoldNormalForm.isLocallyRupert_image_isometry Φ hρ.ne' (x 6 - ρ • Φ !₂[0, 0, h])
      (isLocallyRupert_of_turned h0 (k := -Z - h) (by linarith only [hk]) hX hY hXY (by linarith only [hf]))
    refine hR ?_
    have mv : ∀ i (X' Y' Z' W : ℝ), x i - x 6 = ρ • Φ !₂[X', Y', Z'] → W = Z' + h →
        x 6 - ρ • Φ !₂[0, 0, h] + ρ • Φ !₂[X', Y', W] = x i := by
      intro i X' Y' Z' W hi hW
      have : (!₂[X', Y', W] : ℝ³) = !₂[X', Y', Z'] + !₂[0, 0, h] := by
        ext j; fin_cases j <;> simp [hW]
      rw [this, map_add, smul_add, ← hi]; abel
    rw [image_eq]
    simp only [image_insert, image_singleton] at h1
    rwa [sub_add_cancel, mv 0 _ _ _ _ e0 (by ring), mv 1 _ _ _ _ e1 (by ring), mv 2 _ _ _ _ e2 (by ring), mv 3 _ _ _ _ hy (by ring),
      mv 4 _ _ _ _ hy1 (by ring), mv 5 _ _ _ _ hy2 (by ring)] at h1
  subst hY
  -- the sum of the three edges at the tip is on the axis
  have q0 : x (op 0) - x 6 = (-(Z + X * h) / (3 * h)) • (x (nb 0) - x 6 + (x (nb 1) - x 6) + (x (nb 2) - x 6)) + X • (x (nb 0) - x 6) := by
    refine hy.trans ?_
    rw [e0, e1, e2, coordinates (X := X) (Z := Z) h0.ne']
    simp only [map_add, map_smul]
    module
  exact exists_isometry (p := fun i => x (nb i)) (q := fun i => x (op i)) hLp hLq q0 π

theorem image_eq' (x : Fin 7 → ℝ³) : univ.image x = {x 6, x (nb 0), x (nb 1), x (nb 2), x (op 0), x (op 1), x (op 2)} := by
  rw [image_eq, show nb 0 = 0 from rfl, show nb 1 = 1 from rfl, show nb 2 = 2 from rfl, show op 0 = 3 from rfl, show op 1 = 4 from rfl,
    show op 2 = 5 from rfl]

theorem isSymmetric_of_turn (H : ∀ f ∈ ofs, Face x f) (hR : ¬ IsLocallyRupert (univ.image x)) {G : ℝ³ →ᵃⁱ[ℝ] ℝ³} (h6 : G (x 6) = x 6)
    (hG : ∀ i, G (x (nb i)) = x (nb (i + 1)) ∧ G (x (op i)) = x (op (i + 1))) :
    IsSymmetricSeptopertType (x 6) (fun k => x (nb k)) (fun k => x (op k)) where
  symmetry := symmetry_of_turn H hR h6 hG
  face_app := face_app H
  face_ppq := face_ppq H
  face_qqq := face_qqq H

/-- Proof of `NopertWithThirdTurnHasMirrors`. -/
theorem _root_.MinimalityExtra.nopertWithThirdTurnHasMirrors : MinimalityExtra.NopertWithThirdTurnHasMirrors := by
  intro V g hcard hsol hL hg ⟨v, hv, h2⟩
  have hne : ∃ v ∈ V, g v ≠ v := ⟨v, hv, fun h => h2 (by rw [h, h])⟩
  obtain ⟨x, hinj, rfl, H⟩ := symmetricSevenVertexNopertIsCappedOctahedron V g hcard hsol hL hg hne
  have hg' : ∀ i, ∃ j, g (x i) = x j := fun i => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (hg _ (mem_image_of_mem x (mem_univ i)))
    exact ⟨j, hj.symm⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  obtain ⟨G, h6, hG⟩ := exists_turn H hinj g hg' ⟨i, h2⟩
  exact ⟨x 6, fun k => x (nb k), fun k => x (op k), image_eq' x, isSymmetric_of_turn H hL h6 hG⟩

/-- The same for an isometry whose third power is the identity. -/
theorem of_order_three (vs : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) (hcard : vs.card ≤ 7) (hsol : (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty)
    (hL : ¬ IsLocallyRupert vs) (hg : ∀ v ∈ vs, g v ∈ vs) (hne : ∃ v ∈ vs, g v ≠ v) (h3 : ∀ y, g (g (g y)) = y) :
    ∃ (a : ℝ³) (p q : Fin 3 → ℝ³), vs = {a, p 0, p 1, p 2, q 0, q 1, q 2} ∧ IsSymmetricSeptopertType a p q := by
  obtain ⟨v, hv, h⟩ := hne
  exact nopertWithThirdTurnHasMirrors vs g hcard hsol hL hg ⟨v, hv, fun h2 => h (by have := h3 v; rwa [h2] at this)⟩

end MinimalityExtra.ThirdTurnMirrors
