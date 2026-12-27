module

public import MinimalityExtra.OneBalancedVertex
public import MinimalityExtra.EdgeMeetsPlane

/-!
# Two neighboring wide angles of a bipyramid over a pentagon

Proofs of `BipyramidWithAnEdgeAtAWideAngleIsLocallyRupert`, `BipyramidWithTwoWideAnglesIsLocallyRupert` and `BipyramidWithOneBalancedVertexIsLocallyRupert`. The pentagon is `A B C D E`, the apexes are `P`, `Q`. The notation is that of `OneBalancedVertex`. The angle at `B`, from `A` over `B` to `C`, is at least 180 degrees in the projection along `PQ`.

- `Ring.signs`, `Ring.shadow`: The shadow along the edge `BC` is the quadrilateral `B P A Q`, if the plane through `PQ` parallel to `BC` does not separate `E` strictly from `BC`.
- `Ring.meets`, `Ring.edge`: The plane of `A`, `P`, `Q` meets the edge `BC`. So `EdgeThroughThePlaneOfItsShadowIsLocallyRupert` can be used.
- `cellE`, `viewB`: Otherwise there is a view with the outline around `E`, in the plane of `E`, `P`, `Q`, or a view with the outline around `B`, close to this plane.
- `Good.missing`, `Faces.missing`: If `C` does not have an outline, then one of these outlines and the one around `A` satisfy the conditions of `TwoQuadrilateralsWithACommonDiagonalAreLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoWideAngles

open PlaneThroughTwoEdges (outer_of)
open CentersOfABipyramid (Cen view_inner ρ τ ρ_inj τ_inj)
open OneBalancedVertex

variable {A B C D E P Q a b c d e a' b' c' d' e' y z : ℝ³}

theorem sp (n X Y Q : ℝ³) : ⟪n, X - Y⟫ = ⟪n, X - Q⟫ - ⟪n, Y - Q⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]

theorem line (n m X Y : ℝ³) (α β : ℝ) (Q : ℝ³) : ⟪α • n + β • m, X - Y⟫ = α * (⟪n, X - Q⟫ - ⟪n, Y - Q⟫) + β * (⟪m, X - Q⟫ - ⟪m, Y - Q⟫) := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sp n X Y Q, sp m X Y Q]

theorem br_self (X : ℝ³) : br P Q X (X - Q) = 0 := by simp only [br, det3, PiLp.sub_apply]; ring

theorem br_sub (X Y Z : ℝ³) : br P Q X (Y - Z) = br P Q X (Y - Q) - br P Q X (Z - Q) := by simp only [br, det3, PiLp.sub_apply]; ring

/-! ### The edge `BC` -/

/-- The signs of the faces in the view along `BC`. -/
theorem Ring.signs (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) (h : 0 ≤ br P Q E (C - B)) :
    0 < ⟪e, C - B⟫ ∧ 0 < ⟪e', C - B⟫ ∧ ⟪a, C - B⟫ < 0 ∧ ⟪a', C - B⟫ < 0 := by
  have CE : 0 < br P Q C (E - Q) := by
    have := R.mirror.wide (by rwa [br_flip'])
    rwa [br_flip'] at this
  have hC : 0 < br P Q C (C - B) := by rw [br_sub, br_self, br_anti C B]; linarith [R.o2]
  have hD : 0 < br P Q D (C - B) := by
    have k := br_three (P := P) (Q := Q) C D E (C - B)
    rw [br_anti E C] at k
    refine pos_of_mul_pos_right (a := br P Q C (E - Q)) ?_ CE.le
    linarith [mul_nonneg R.o3.le h, mul_pos R.o4 hC]
  obtain ⟨k4, p4, j4⟩ := R.j4
  obtain ⟨k5, p5, j5⟩ := R.j5
  obtain ⟨m4, q4, l4⟩ := R.k4
  obtain ⟨m5, q5, l5⟩ := R.k5
  have hc : 0 < ⟪c, C - B⟫ := by rw [sp _ _ _ Q, R.s3.uA]; linarith [R.s3.uE]
  have hc' : 0 < ⟪c', C - B⟫ := by rw [sp _ _ _ Q, R.s3.vA]; linarith [R.s3.vE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [j5, j4]; linarith [mul_pos p4 hD, mul_nonneg p5.le h]
  · rw [l5, l4]; linarith [mul_pos q4 hD, mul_nonneg q5.le h]
  · rw [sp _ _ _ Q, R.s1.uB]; linarith [R.s1.uC]
  · rw [sp _ _ _ Q, R.s1.vB]; linarith [R.s1.vC]

theorem comb {α β s t : ℝ} (α0 : 0 < α) (β0 : 0 < β) (hs : s ≤ 0) (ht : t ≤ 0) (h : s < 0 ∨ t < 0) : α * s + β * t < 0 := by
  rcases h with h | h
  · linarith [mul_pos α0 (neg_pos.2 h), mul_nonneg β0.le (neg_nonneg.2 ht)]
  · linarith [mul_pos β0 (neg_pos.2 h), mul_nonneg α0.le (neg_nonneg.2 hs)]

/-- The shadow along `BC` is the quadrilateral `B P A Q`. -/
theorem Ring.shadow (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) (h : 0 ≤ br P Q E (C - B)) :
    HasOutline ![B, P, A, Q, D, E] (C - B) ![0, 1, 2, 3] := by
  obtain ⟨e0, e0', a0, a0'⟩ := Ring.signs R q h
  have S1 := R.s1
  have S2 := R.s2
  have S5 := R.s5
  have QQ : ∀ n : ℝ³, ⟪n, Q - Q⟫ = 0 := fun n => by rw [sub_self, inner_zero_right]
  refine ⟨fun k => by rw [k, inner_zero_right] at e0; exact lt_irrefl _ e0, fun i => ?_⟩
  fin_cases i
  · refine ⟨b, by rw [sp _ _ _ Q, S2.uA, S2.uB, sub_self], ?_, fun j h1 h2 => ?_⟩
    · change ⟪b, P - B⟫ = 0
      rw [sp _ _ _ Q, S2.uA, S2.ug, sub_self]
    · fin_cases j
      · exact absurd rfl h1
      · exact absurd rfl h2
      · change ⟪b, A - B⟫ < 0
        rw [sp _ _ _ Q, S2.uA]; linarith [S2.uE]
      · change ⟪b, Q - B⟫ < 0
        rw [sp _ _ _ Q, S2.uA, QQ]; norm_num
      · change ⟪b, D - B⟫ < 0
        rw [sp _ _ _ Q, S2.uA]; linarith [S2.uC]
      · change ⟪b, E - B⟫ < 0
        rw [sp _ _ _ Q, S2.uA]; linarith [S2.uD]
  · refine ⟨(-⟪a, C - B⟫) • e + ⟪e, C - B⟫ • a, ?_, ?_, fun j h1 h2 => ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    · change ⟪_, A - P⟫ = 0
      rw [line _ _ _ _ _ _ Q, S1.uA, S1.ug, S5.uB, S5.ug]; ring
    · fin_cases j
      · change ⟪_, B - P⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.ug, S5.ug]
        exact comb (neg_pos.2 a0) e0 (by linarith [S5.uC]) (by linarith [S1.uB]) (.inl (by linarith [S5.uC]))
      · exact absurd rfl h1
      · exact absurd rfl h2
      · change ⟪_, Q - P⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.ug, S5.ug, QQ, QQ]
        exact comb (neg_pos.2 a0) e0 (by norm_num) (by norm_num) (.inl (by norm_num))
      · change ⟪_, D - P⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.ug, S5.ug]
        exact comb (neg_pos.2 a0) e0 (by linarith [S5.uE]) (by linarith [S1.uD]) (.inl (by linarith [S5.uE]))
      · change ⟪_, E - P⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.ug, S5.ug]
        exact comb (neg_pos.2 a0) e0 (by linarith [S5.uA]) (by linarith [S1.uE]) (.inr (by linarith [S1.uE]))
  · refine ⟨(-⟪a', C - B⟫) • e' + ⟪e', C - B⟫ • a', ?_, ?_, fun j h1 h2 => ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    · change ⟪_, Q - A⟫ = 0
      rw [line _ _ _ _ _ _ Q, S1.vA, S5.vB, QQ, QQ]; ring
    · fin_cases j
      · change ⟪_, B - A⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.vA, S5.vB]
        exact comb (neg_pos.2 a0') e0' (by linarith [S5.vC]) (by linarith [S1.vB]) (.inl (by linarith [S5.vC]))
      · change ⟪_, P - A⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.vA, S5.vB, S1.vg, S5.vg]
        exact comb (neg_pos.2 a0') e0' (by norm_num) (by norm_num) (.inl (by norm_num))
      · exact absurd rfl h1
      · exact absurd rfl h2
      · change ⟪_, D - A⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.vA, S5.vB]
        exact comb (neg_pos.2 a0') e0' (by linarith [S5.vE]) (by linarith [S1.vD]) (.inl (by linarith [S5.vE]))
      · change ⟪_, E - A⟫ < 0
        rw [line _ _ _ _ _ _ Q, S1.vA, S5.vB]
        exact comb (neg_pos.2 a0') e0' (by linarith [S5.vA]) (by linarith [S1.vE]) (.inr (by linarith [S1.vE]))
  · refine ⟨b', by rw [sp _ _ _ Q, S2.vA, S2.vB, sub_self], ?_, fun j h1 h2 => ?_⟩
    · change ⟪b', B - Q⟫ = 0
      exact S2.vA
    · fin_cases j
      · exact absurd rfl h2
      · change ⟪b', P - Q⟫ < 0
        rw [S2.vg]; norm_num
      · exact S2.vE
      · exact absurd rfl h1
      · exact S2.vC
      · exact S2.vD

/-- The plane of `A`, `P`, `Q` meets the edge `BC`. -/
theorem Ring.meets (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) : (segment ℝ B C ∩ affineSpan ℝ {P, A, Q}).Nonempty := by
  have o := R.o1
  have id : br P Q C (A - Q) • (B - Q) + br P Q A (B - Q) • (C - Q) = det3 (A - Q) (B - Q) (C - Q) • (P - Q) - br P Q B (C - Q) • (A - Q) := by
    ext i; fin_cases i <;> simp [br, det3] <;> ring
  obtain ⟨u, hu⟩ : ∃ u, u = br P Q C (A - Q) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = br P Q A (B - Q) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = det3 (A - Q) (B - Q) (C - Q) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = br P Q B (C - Q) := ⟨_, rfl⟩
  rw [← hu, ← hv, ← hg, ← hw] at id
  rw [← hu] at q
  rw [← hv] at o
  have uv : 0 < u + v := by linarith
  have e1 : (u + v)⁻¹ * u + (u + v)⁻¹ * v = 1 := by rw [← mul_add, inv_mul_cancel₀ uv.ne']
  refine ⟨((u + v)⁻¹ * u) • B + ((u + v)⁻¹ * v) • C, ⟨_, _, mul_nonneg (inv_pos.2 uv).le q, mul_nonneg (inv_pos.2 uv).le o.le, e1, rfl⟩, ?_⟩
  refine EdgeRow.mem_plane (β := (u + v)⁻¹ * g) (γ := -((u + v)⁻¹ * w)) (δ := 1 - (u + v)⁻¹ * g + (u + v)⁻¹ * w) (by ring) ?_
  have k := congrArg (fun y => (u + v)⁻¹ • y) id
  have k2 : ((u + v)⁻¹ * u) • B + ((u + v)⁻¹ * v) • C = (u + v)⁻¹ • (u • (B - Q) + v • (C - Q)) + ((u + v)⁻¹ * u + (u + v)⁻¹ * v) • Q := by module
  rw [k2, id, e1]; module

/-- `B` is wide, and the plane through the axis parallel to `BC` does not separate `E` from `BC`. -/
theorem Ring.edge (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) (h : 0 ≤ br P Q E (C - B)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L ((Fin.cons C ![B, P, A, Q, D, E] : Fin 7 → ℝ³) i)) :=
  edgeThroughThePlaneOfItsShadowIsLocallyRupert 6 ![B, P, A, Q, D, E] C ![0, 1, 2, 3] le_rfl (by decide) (Ring.shadow R q h) (Ring.meets R q) L

/-! ### Views in the direction of `E` -/

/-- The directions `y - h • (P - Q)`, with the faces at `B` hidden. -/
theorem cellB (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (h1 : ⟪b, y⟫ + ⟪b', y⟫ < 0) (h2 : 0 < ⟪c, y⟫ + ⟪c', y⟫) (hB : 0 ≤ br P Q B y)
    (hb : ⟪b, y⟫ < ⟪c, y⟫) (hb' : ⟪b', y⟫ < ⟪c', y⟫) (hd : ⟪c, y⟫ < ⟪d, y⟫) (hd' : ⟪c', y⟫ < ⟪d', y⟫) (he : ⟪c, y⟫ < ⟪e, y⟫) (he' : ⟪c', y⟫ < ⟪e', y⟫) :
    ∃ h : ℝ, Cell a b c d e a' b' c' d' e' (y - h • (P - Q)) := by
  obtain ⟨h, m1, m2⟩ : ∃ h : ℝ, max ⟪b, y⟫ (-⟪c', y⟫) < h ∧ h < min (-⟪b', y⟫) ⟪c, y⟫ :=
    exists_between (max_lt (lt_min (by linarith) hb) (lt_min (by linarith) (by linarith)))
  obtain ⟨m1, m3⟩ := max_lt_iff.1 m1
  obtain ⟨m2, m4⟩ := lt_min_iff.1 m2
  obtain ⟨k, k0, j⟩ := R.j2
  obtain ⟨l, l0, j'⟩ := R.k2
  have s := mul_nonneg k0.le hB
  have s' := mul_nonneg l0.le hB
  have ja := j y
  have ja' := j' y
  have ev : ∀ n : ℝ³, ⟪n, y - h • (P - Q)⟫ = ⟪n, y⟫ - h * ⟪n, P - Q⟫ := fun n => by rw [inner_sub_right, real_inner_smul_right]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ev]
  · rw [R.s1.ug]; linarith
  · rw [R.s2.ug]; linarith
  · rw [R.s3.ug]; linarith
  · rw [R.s4.ug]; linarith
  · rw [R.s5.ug]; linarith
  · rw [R.s1.vg]; linarith
  · rw [R.s2.vg]; linarith
  · rw [R.s3.vg]; linarith
  · rw [R.s4.vg]; linarith
  · rw [R.s5.vg]; linarith

/-- The view in the plane of `E`, `P`, `Q` with the faces at `E` hidden. -/
theorem cellE (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (t : 0 ≤ br P Q B (E - Q)) (CE : 0 < br P Q C (E - Q)) (h : ⟪c, E - Q⟫ + ⟪c', E - Q⟫ < 0) :
    ∃ h : ℝ, Cell d e a b c d' e' a' b' c' (h • (P - Q) - (E - Q)) := by
  obtain ⟨h, m1, m2⟩ : ∃ h : ℝ, max ⟪c, E - Q⟫ 0 < h ∧ h < min (-⟪c', E - Q⟫) 1 :=
    exists_between (max_lt (lt_min (by linarith) R.s3.uC) (lt_min (by linarith [R.s3.vC]) one_pos))
  obtain ⟨m1, m3⟩ := max_lt_iff.1 m1
  obtain ⟨m2, m4⟩ := lt_min_iff.1 m2
  obtain ⟨k2, p2, j2⟩ := R.j2
  obtain ⟨l2, q2, i2⟩ := R.k2
  obtain ⟨k3, p3, j3⟩ := R.j3
  obtain ⟨l3, q3, i3⟩ := R.k3
  have s2 := mul_nonneg p2.le t
  have t2 := mul_nonneg q2.le t
  have s3 := mul_pos p3 CE
  have t3 := mul_pos q3 CE
  have r2 := j2 (E - Q)
  have u2 := i2 (E - Q)
  have r3 := j3 (E - Q)
  have u3 := i3 (E - Q)
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [view_inner]
  · rw [R.s4.ug, R.s4.uB]; linarith
  · rw [R.s5.ug, R.s5.uA]; linarith
  · rw [R.s1.ug]; linarith
  · rw [R.s2.ug]; linarith
  · rw [R.s3.ug]; linarith
  · rw [R.s4.vg, R.s4.vB]; linarith
  · rw [R.s5.vg, R.s5.vA]; linarith
  · rw [R.s1.vg]; linarith
  · rw [R.s2.vg]; linarith
  · rw [R.s3.vg]; linarith

theorem small {ι : Type*} [Finite ι] (f g : ι → ℝ) (h : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < f i + ε * g i := by
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < f i + ε * g i := eventually_all.2 fun i => by
    have k : Continuous fun ε : ℝ => f i + ε * g i := by fun_prop
    exact ((k.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using h i))
  obtain ⟨ε, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- A view with the outline around `B`, close to the plane of `E`, `P`, `Q`. In this view, `A` and `E` are on one side of the line `PQ`, and `B` and `C` on the other side. -/
theorem viewB (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (t : 0 ≤ br P Q B (E - Q)) (CE : 0 < br P Q C (E - Q)) (h1 : ⟪b, E - Q⟫ + ⟪b', E - Q⟫ < 0) (h2 : 0 ≤ ⟪c, E - Q⟫ + ⟪c', E - Q⟫) :
    ∃ z, Cell a b c d e a' b' c' d' e' z ∧ br P Q A z ≤ 0 ∧ br P Q E z ≤ 0 ∧ 0 ≤ br P Q B z ∧ 0 ≤ br P Q C z := by
  obtain ⟨k3, p3, j3⟩ := R.j3
  obtain ⟨l3, q3, i3⟩ := R.k3
  have r3 := j3 (E - Q)
  have u3 := i3 (E - Q)
  have s3 := mul_pos p3 CE
  have t3 := mul_pos q3 CE
  obtain ⟨ε, ε0, h⟩ := small
    ![-(⟪b, E - Q⟫ + ⟪b', E - Q⟫), ⟪c, E - Q⟫ - ⟪b, E - Q⟫, ⟪c', E - Q⟫ - ⟪b', E - Q⟫, ⟪d, E - Q⟫ - ⟪c, E - Q⟫, ⟪d', E - Q⟫ - ⟪c', E - Q⟫, ⟪e, E - Q⟫ - ⟪c, E - Q⟫, ⟪e', E - Q⟫ - ⟪c', E - Q⟫, -br P Q A (E - Q)]
    ![-(⟪b, C - Q⟫ + ⟪b', C - Q⟫), ⟪c, C - Q⟫ - ⟪b, C - Q⟫, ⟪c', C - Q⟫ - ⟪b', C - Q⟫, ⟪d, C - Q⟫ - ⟪c, C - Q⟫, ⟪d', C - Q⟫ - ⟪c', C - Q⟫, ⟪e, C - Q⟫ - ⟪c, C - Q⟫, ⟪e', C - Q⟫ - ⟪c', C - Q⟫, -br P Q A (C - Q)]
    (fun i => by
      fin_cases i
      · change 0 < -(_ + _); linarith
      · change 0 < _ - _; linarith
      · change 0 < _ - _; linarith
      · change 0 < _ - _; rw [R.s4.uB]; linarith [R.s3.uC]
      · change 0 < _ - _; rw [R.s4.vB]; linarith [R.s3.vC]
      · change 0 < _ - _; rw [R.s5.uA]; linarith [R.s3.uC]
      · change 0 < _ - _; rw [R.s5.vA]; linarith [R.s3.vC]
      · change 0 < -br P Q A (E - Q); rw [← br_anti]; exact R.o5)
  have h0 : 0 < -(⟪b, E - Q⟫ + ⟪b', E - Q⟫) + ε * -(⟪b, C - Q⟫ + ⟪b', C - Q⟫) := h 0
  have h3 : 0 < ⟪c, E - Q⟫ - ⟪b, E - Q⟫ + ε * (⟪c, C - Q⟫ - ⟪b, C - Q⟫) := h 1
  have h4 : 0 < ⟪c', E - Q⟫ - ⟪b', E - Q⟫ + ε * (⟪c', C - Q⟫ - ⟪b', C - Q⟫) := h 2
  have h5 : 0 < ⟪d, E - Q⟫ - ⟪c, E - Q⟫ + ε * (⟪d, C - Q⟫ - ⟪c, C - Q⟫) := h 3
  have h6 : 0 < ⟪d', E - Q⟫ - ⟪c', E - Q⟫ + ε * (⟪d', C - Q⟫ - ⟪c', C - Q⟫) := h 4
  have h7 : 0 < ⟪e, E - Q⟫ - ⟪c, E - Q⟫ + ε * (⟪e, C - Q⟫ - ⟪c, C - Q⟫) := h 5
  have h8 : 0 < ⟪e', E - Q⟫ - ⟪c', E - Q⟫ + ε * (⟪e', C - Q⟫ - ⟪c', C - Q⟫) := h 6
  have h9 : 0 < -br P Q A (E - Q) + ε * -br P Q A (C - Q) := h 7
  have ev : ∀ n : ℝ³, ⟪n, (1 : ℝ) • (E - Q) + ε • (C - Q)⟫ = ⟪n, E - Q⟫ + ε * ⟪n, C - Q⟫ := fun n => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, one_mul]
  have bv : ∀ X : ℝ³, br P Q X ((1 : ℝ) • (E - Q) + ε • (C - Q)) = br P Q X (E - Q) + ε * br P Q X (C - Q) := fun X => by rw [br_comb, one_mul]
  have hB : 0 ≤ br P Q B ((1 : ℝ) • (E - Q) + ε • (C - Q)) := by rw [bv]; linarith [mul_pos ε0 R.o2]
  obtain ⟨h, K⟩ := cellB (y := (1 : ℝ) • (E - Q) + ε • (C - Q)) R (by rw [ev, ev]; linarith) (by rw [ev, ev, R.s3.uA, R.s3.vA]; linarith) hB (by rw [ev, ev]; linarith) (by rw [ev, ev]; linarith)
    (by rw [ev, ev]; linarith) (by rw [ev, ev]; linarith) (by rw [ev, ev]; linarith) (by rw [ev, ev]; linarith)
  have sh : ∀ X y : ℝ³, br P Q X (y - h • (P - Q)) = br P Q X y := fun X y => by simp only [br, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨_, K, ?_, ?_, ?_, ?_⟩ <;> rw [sh]
  · rw [bv]; linarith
  · rw [bv, br_self, br_anti E C]; linarith [mul_pos ε0 CE]
  · exact hB
  · rw [bv, br_self]; linarith

/-! ### The theorems -/

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {u : ℝ³}

theorem image_comp {σ : Fin 7 → Fin 7} (hσ : Function.Surjective σ) (f : Fin 7 → ℝ³) : (univ.image fun i => f (σ i)) = univ.image f := by
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => by obtain ⟨j, rfl⟩ := hσ i; exact ⟨j, hi⟩⟩

theorem names {y : Fin 7 → ℝ³} (σ : Fin 7 → Fin 7) (hσ : Function.Surjective σ) (e : y = fun i => x (σ i)) {L : ℝ³ ≃ₗ[ℝ] ℝ³} (h : IsLocallyRupert (univ.image fun i => L (y i))) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  rw [e] at h
  rwa [image_comp hσ fun i => L (x i)] at h

theorem Good.edge (G : Good x U V) (q : 0 ≤ br (x 5) (x 6) (x 2) (x 0 - x 6)) (h : 0 ≤ br (x 5) (x 6) (x 4) (x 2 - x 1)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) :=
  names ![2, 1, 5, 0, 6, 3, 4] (by decide) (by funext i; fin_cases i <;> rfl) (Ring.edge G q h L)

/-- `D E A B C` is `0 1 2 3 4`. The vertices `2` and `3` are wide, and `4` has no outline. -/
theorem Good.missing (G : Good x U V) (F : Faces x U V) (t : 0 ≤ br (x 5) (x 6) (x 3) (x 1 - x 6)) (q : 0 ≤ br (x 5) (x 6) (x 4) (x 2 - x 6))
    (nC : ¬ ∃ u, Cen x 3 0 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G.rot.rot
  rcases le_or_gt 0 (br (x 5) (x 6) (x 1) (x 4 - x 3)) with h | h
  · exact names ![4, 3, 5, 2, 6, 0, 1] (by decide) (by funext i; fin_cases i <;> rfl) (Ring.edge R q h L)
  have CE : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6) := by
    have := R.mirror.wide (by rwa [br_flip'])
    rwa [br_flip'] at this
  have DA := R.wide q
  obtain ⟨z, K⟩ | ⟨s, -, -, K⟩ := R.next q
  · exact (nC ⟨z, F.cen4 K⟩).elim
  have m : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos
  -- the line `34` separates `1` from the axis
  have w : ⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫ < 0 := by
    have k := br_inner (P := x 5) (Q := x 6) (U 3 + V 3) (x 3) (x 4) (x 1 - x 6)
    simp only [inner_add_left, R.s2.uA, R.s2.uB, R.s2.vA, R.s2.vB, R.s2.ug, R.s2.vg] at k
    rw [br_sub] at h
    rw [br_anti (x 3) (x 1), br_anti (x 4) (x 1)] at k
    have o := R.o2
    by_contra! g
    linarith [mul_nonneg o.le g]
  have zA : br (x 5) (x 6) (x 2) (x 2 - x 6) = 0 := br_self _
  have w1 : br (x 5) (x 6) (x 2) (x 1 - x 6) ≤ 0 := by rw [br_anti]; exact neg_nonpos.2 R.o5.le
  rcases lt_or_ge (⟪U 4, x 1 - x 6⟫ + ⟪V 4, x 1 - x 6⟫) 0 with g | g
  · obtain ⟨h, K'⟩ := cellE R t CE g
    refine isLocallyRupert_of (F.cen1 K').flip (F.cen2 K) (by decide) ?_ ?_ ?_ ?_ L <;> simp only [br_view]
    · rw [br_self, mul_zero]
    · rw [br_anti (x 1) (x 0), br_anti (x 1) (x 3)]; exact m (neg_nonpos.2 R.o4.le) (neg_nonpos.2 t)
    · refine m w1 ?_
      rw [br_anti]; exact neg_nonpos.2 DA.le
    · rw [zA, mul_zero]
  · obtain ⟨v, K', v1, v2, v3, v4⟩ := viewB R t CE w g
    refine isLocallyRupert_of (F.cen3 K') (F.cen2 K) (by decide) (m v1 v2) (mul_nonneg v4 v3) ?_ ?_ L <;> simp only [br_view]
    · refine m w1 ?_
      rw [br_anti]; exact neg_nonpos.2 q
    · rw [zA, mul_zero]

theorem Faces.missing (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0) (nC : ¬ ∃ u, Cen x 3 0 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  obtain ⟨U', V', F', G⟩ | ⟨U', V', F', G⟩ := F.ring
  · exact Good.missing G F' (Good.bad' G.o2 h1) (Good.bad G.o4 h4) nC L
  · refine of_swap L (Good.missing G F' (Good.bad' G.o2 ?_) (Good.bad G.o4 ?_) ?_ L)
    · change O (fun i => x (τ i)) 1 2 * O (fun i => x (τ i)) 1 3 ≤ 0
      rwa [O_swap 1 2, O_swap 1 3, neg_mul_neg]
    · change O (fun i => x (τ i)) 4 3 * O (fun i => x (τ i)) 4 2 ≤ 0
      rwa [O_swap 4 3, O_swap 4 2, neg_mul_neg]
    · rwa [cen_swap (by decide) (by decide)]

theorem _root_.MinimalityExtra.bipyramidWithAnEdgeAtAWideAngleIsLocallyRupert : BipyramidWithAnEdgeAtAWideAngleIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h0 h L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  -- the last condition, with `br`
  have key : ∀ {P Q : ℝ³}, 0 < br P Q (x 1) (x 2 - Q) → 0 ≤ det3 (P - Q) (x 1 - x 2) (x 4 - Q) * det3 (P - Q) (x 1 - x 2) (x 1 - Q) → 0 ≤ br P Q (x 4) (x 2 - x 1) := fun {P Q} o2 h => by
    have e1 : det3 (P - Q) (x 1 - x 2) (x 4 - Q) = br P Q (x 4) (x 2 - x 1) := by simp only [br, det3, PiLp.sub_apply]; ring
    have e2 : det3 (P - Q) (x 1 - x 2) (x 1 - Q) = br P Q (x 1) (x 2 - Q) := by simp only [br, det3, PiLp.sub_apply]; ring
    rw [e1, e2] at h
    exact nonneg_of_mul_nonneg_left h o2
  obtain ⟨U', V', -, G⟩ | ⟨U', V', -, G⟩ := F.ring
  · exact Good.edge G (Good.bad' G.o1 h0) (key G.o2 h) L
  · refine of_swap L (Good.edge G (Good.bad' G.o1 ?_) (key G.o2 ?_) L)
    · change O (fun i => x (τ i)) 0 1 * O (fun i => x (τ i)) 0 2 ≤ 0
      rwa [O_swap 0 1, O_swap 0 2, neg_mul_neg]
    · have e : ∀ i : Fin 7, det3 (x 6 - x 5) (x 1 - x 2) (x i - x 5) = -det3 (x 5 - x 6) (x 1 - x 2) (x i - x 6) := fun i => by simp only [det3, PiLp.sub_apply]; ring
      change 0 ≤ det3 (x 6 - x 5) (x 1 - x 2) (x 4 - x 5) * det3 (x 6 - x 5) (x 1 - x 2) (x 1 - x 5)
      rwa [e, e, neg_mul_neg]

theorem _root_.MinimalityExtra.bipyramidWithTwoWideAnglesIsLocallyRupert : BipyramidWithTwoWideAnglesIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 hn L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  by_cases n4 : ∃ u, Cen x 3 0 5 6 u
  · refine of_mirror L (Faces.missing F.mirror h4 h1 (fun ⟨u, C⟩ => hn ⟨⟨u, outline_of ?_⟩, ?_⟩) L)
    · exact (back ρρ ρρ C).flip
    · obtain ⟨u, C⟩ := n4
      exact ⟨u, outline_of C⟩
  · exact Faces.missing F h1 h4 n4 L

theorem _root_.MinimalityExtra.bipyramidWithOneBalancedVertexIsLocallyRupert : BipyramidWithOneBalancedVertexIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 hw hn L
  have W := Faces.bal ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ h1 h4
  refine bipyramidWithTwoWideAnglesIsLocallyRupert x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h1 h4 (fun ⟨⟨u', C'⟩, u, C⟩ => ?_) L
  exact W.pair (CentersOfABipyramid.cen_of C) (CentersOfABipyramid.cen_of C') hw (fun ⟨r, r0, h⟩ => (hn r r0).1 h) (fun ⟨r, r0, h⟩ => (hn r r0).2.1 h)
    (fun ⟨r, r0, h⟩ => (hn r r0).2.2.1 h) (fun ⟨r, r0, h⟩ => (hn r r0).2.2.2 h)

/-! ### Examples -/

theorem _root_.MinimalityExtra.OneBalancedVertex.Faces.cell4 (F : Faces x U V) (C : Cen x 3 0 5 6 u) : ∃ v, Cell (U 3) (U 4) (U 0) (U 1) (U 2) (V 3) (V 4) (V 0) (V 1) (V 2) v :=
  F.rot.rot.cell3 (Cen.comp (σ := fun i => σ (σ i)) (b := 2) (d := 4) (p := 5) (q := 6) (by decide) C)

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- The hypotheses of `BipyramidWithAnEdgeAtAWideAngleIsLocallyRupert` hold for this solid. -/
noncomputable def exE : Fin 7 → ℝ³ :=
  ![!₂[0, 1, -2], !₂[-2, -1, 2], !₂[1, -2, 1], !₂[2, -2, 0], !₂[2, -1, 0], !₂[0, 0, 3], !₂[0, 0, -3]]

/-- The outer normals of `exE` at the apex `5`. -/
noncomputable def exEU : Fin 5 → ℝ³ := ![!₂[-3, 5, 1], !₂[0, -1, 1], !₂[2, -1, 2], !₂[3, 0, 2], !₂[4, 5, 1]]

/-- The outer normals of `exE` at the apex `6`. -/
noncomputable def exEV : Fin 5 → ℝ³ := ![!₂[-3, 1, -1], !₂[-6, -13, -5], !₂[-2, -5, -2], !₂[3, 0, -2], !₂[2, 1, -1]]

theorem exE_faces : Faces exE exEU exEV := by
  refine ⟨outer_of 3 ?_, outer_of 3 ?_, outer_of 6 ?_, outer_of 6 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 15 ?_, outer_of 6 ?_, outer_of 6 ?_, outer_of 3 ?_⟩ <;> simp only [exEU, exEV] <;> face exE

theorem exE_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exE i)) := by
  have F := exE_faces
  refine bipyramidWithAnEdgeAtAWideAngleIsLocallyRupert exE exEU exEV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ L
  · simp [exE, det3]
  · simp [exE, det3]; norm_num

/-- The hypotheses of `BipyramidWithOneBalancedVertexIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  have F := ex_faces
  exact bipyramidWithOneBalancedVertexIsLocallyRupert ex exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 ex_wrong ex_noView L

/-- The hypotheses of `BipyramidWithTwoWideAnglesIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  have F := ex_faces
  exact bipyramidWithTwoWideAnglesIsLocallyRupert ex exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 (fun h => ex_no4 h.2) L

end MinimalityExtra.TwoWideAngles
