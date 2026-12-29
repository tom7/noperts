module

public import MinimalityExtra.CubeBasic

/-!
# Solids of the type of the cube: views with two or three visible faces

* `Cube.two`: Exactly two neighboring faces are visible. If the lower end of their common edge has a higher neighbor on the
  rim, the solid is locally Rupert.
* `Cube.three`: Exactly three faces at a vertex are visible. If the rim has one peak, the solid is locally Rupert.

All inequalities are strict here. In special positions the views come from `EdgeShadow.exists_generic_view`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.LexView

namespace Minimality.CubeType

variable {V : Finset ℝ³} {F G x y u : ℝ³}

theorem Step.sub (h : Step V F G x y) (u : ℝ³) : ∃ l : ℝ, 0 < l ∧ ⟪y, u⟫ - ⟪x, u⟫ = l * det3 F G u := by
  obtain ⟨l, hl, e⟩ := h.dir
  exact ⟨l, hl, by rw [← inner_sub_left, e, real_inner_smul_left]; rfl⟩

theorem Step.lt (h : Step V F G x y) (hd : 0 < det3 F G u) : ⟪x, u⟫ < ⟪y, u⟫ := by
  obtain ⟨l, hl, e⟩ := h.sub u
  linarith [mul_pos hl hd]

theorem Step.gt (h : Step V F G x y) (hd : det3 F G u < 0) : ⟪y, u⟫ < ⟪x, u⟫ := by
  obtain ⟨l, hl, e⟩ := h.sub u
  linarith [mul_neg_of_pos_of_neg hl hd]

theorem Step.le (h : Step V F G x y) (hd : 0 ≤ det3 F G u) : ⟪x, u⟫ ≤ ⟪y, u⟫ := by
  obtain ⟨l, hl, e⟩ := h.sub u
  linarith [mul_nonneg hl.le hd]

theorem Step.ge (h : Step V F G x y) (hd : det3 F G u ≤ 0) : ⟪y, u⟫ ≤ ⟪x, u⟫ := by
  obtain ⟨l, hl, e⟩ := h.sub u
  linarith [mul_nonneg hl.le (neg_nonneg.2 hd)]

/-- Around a hexagon with these heights no two corners that are not neighbors are both peaks (not lower than either
neighbor). -/
def UnimodalOutline (h₀ h₁ h₂ h₃ h₄ h₅ : ℝ) : Prop :=
  (h₅ ≤ h₀ → h₁ ≤ h₀ → h₁ ≤ h₂ → h₃ ≤ h₂ → False) ∧ (h₅ ≤ h₀ → h₁ ≤ h₀ → h₂ ≤ h₃ → h₄ ≤ h₃ → False) ∧
  (h₅ ≤ h₀ → h₁ ≤ h₀ → h₃ ≤ h₄ → h₅ ≤ h₄ → False) ∧ (h₀ ≤ h₁ → h₂ ≤ h₁ → h₂ ≤ h₃ → h₄ ≤ h₃ → False) ∧
  (h₀ ≤ h₁ → h₂ ≤ h₁ → h₃ ≤ h₄ → h₅ ≤ h₄ → False) ∧ (h₀ ≤ h₁ → h₂ ≤ h₁ → h₄ ≤ h₅ → h₀ ≤ h₅ → False) ∧
  (h₁ ≤ h₂ → h₃ ≤ h₂ → h₃ ≤ h₄ → h₅ ≤ h₄ → False) ∧ (h₁ ≤ h₂ → h₃ ≤ h₂ → h₄ ≤ h₅ → h₀ ≤ h₅ → False) ∧
  (h₂ ≤ h₃ → h₄ ≤ h₃ → h₄ ≤ h₅ → h₀ ≤ h₅ → False)

theorem Step.rim (h : Step V F G x y) (h1 : 0 < ⟪F, u⟫) (h2 : ⟪G, u⟫ < 0) : RimStep V u 0 F G x y :=
  ⟨h, Or.inl h1, Or.inl (by linarith)⟩

theorem hasInwardMotion_of_unimodalOutline {r₀ r₁ r₂ r₃ r₄ r₅ F₀ F₁ F₂ F₃ F₄ F₅ G₀ G₁ G₂ G₃ G₄ G₅ : ℝ³}
    (hu : u ≠ 0) (hnd : [r₀, r₁, r₂, r₃, r₄, r₅].Nodup)
    (s₀ : RimStep V u 0 F₀ G₀ r₀ r₁) (s₁ : RimStep V u 0 F₁ G₁ r₁ r₂) (s₂ : RimStep V u 0 F₂ G₂ r₂ r₃)
    (s₃ : RimStep V u 0 F₃ G₃ r₃ r₄) (s₄ : RimStep V u 0 F₄ G₄ r₄ r₅) (s₅ : RimStep V u 0 F₅ G₅ r₅ r₀)
    (h : UnimodalOutline ⟪r₀, u⟫ ⟪r₁, u⟫ ⟪r₂, u⟫ ⟪r₃, u⟫ ⟪r₄, u⟫ ⟪r₅, u⟫) : HasInwardMotion V := by
  obtain ⟨h02, h03, h04, h13, h14, h15, h24, h25, h35⟩ := h
  exact hasInwardMotion_of_hexagon hu hnd s₀ s₁ s₂ s₃ s₄ s₅ rfl rfl rfl rfl rfl rfl
    (fun a b c d => h02 (s₅.le a) (s₀.ge b) (s₁.le c) (s₂.ge d))
    (fun a b c d => h03 (s₅.le a) (s₀.ge b) (s₂.le c) (s₃.ge d))
    (fun a b c d => h04 (s₅.le a) (s₀.ge b) (s₃.le c) (s₄.ge d))
    (fun a b c d => h13 (s₀.le a) (s₁.ge b) (s₂.le c) (s₃.ge d))
    (fun a b c d => h14 (s₀.le a) (s₁.ge b) (s₃.le c) (s₄.ge d))
    (fun a b c d => h15 (s₀.le a) (s₁.ge b) (s₄.le c) (s₅.ge d))
    (fun a b c d => h24 (s₁.le a) (s₂.ge b) (s₃.le c) (s₄.ge d))
    (fun a b c d => h25 (s₁.le a) (s₂.ge b) (s₄.le c) (s₅.ge d))
    (fun a b c d => h35 (s₂.le a) (s₃.ge b) (s₄.le c) (s₅.ge d))

theorem det_r {x y z : ℝ³} (h : 0 < det3 x y z) : 0 < det3 z x y := by rwa [det3_rot z x y] at h

theorem det_l {x y z : ℝ³} (h : 0 < det3 x y z) : 0 < det3 y z x := by rwa [det3_rot x y z]

namespace Cube
variable {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³} {i i' j j' k k' : Fin 2}

/-- The other two pairs of faces can be exchanged. -/
theorem swap (C : Cube V v a b c) : Cube V (fun i j k => v i k j) a c b :=
  ⟨fun x => (C.mem x).trans ⟨fun ⟨i, j, k, h⟩ => ⟨i, k, j, h⟩, fun ⟨i, j, k, h⟩ => ⟨i, k, j, h⟩⟩,
    fun _ _ _ _ _ => C.a0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.a1 _ _ _ _ _ _ h,
    fun _ _ _ _ _ => C.c0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.c1 _ _ _ _ _ _ h,
    fun _ _ _ _ _ => C.b0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.b1 _ _ _ _ _ _ h⟩

/-- Two of the three faces are replaced by the opposite ones: The orientation is the same. -/
theorem det_two (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (hd : 0 < det3 (a i) (b j) (c k)) :
    0 < det3 (a i') (b j') (c k) := by
  have h1 := C.det_flip hi hd
  have h2 := C.rot.det_flip' (i := j) (i' := j') hj (j := k) (k := i') (by rwa [det3_rot])
  rwa [det3_rot] at h2

theorem det_two_bc (C : Cube V v a b c) (hj : j ≠ j') (hk : k ≠ k') (hd : 0 < det3 (a i) (b j) (c k)) :
    0 < det3 (a i) (b j') (c k') := det_r (C.rot.det_two hj hk (det_l hd))

theorem det_two_ac (C : Cube V v a b c) (hi : i ≠ i') (hk : k ≠ k') (hd : 0 < det3 (a i) (b j) (c k)) :
    0 < det3 (a i') (b j) (c k') := det_l (C.rot.rot.det_two hk hi (det_r hd))

/-- The height along the edge between `b j` and `c k`, as a determinant. -/
theorem heightA (C : Cube V v a b c) (hi : i ≠ i') (j k : Fin 2) (u : ℝ³) :
    ∃ α : ℝ, 0 < α ∧ det3 (b j) (c k) u = α * (det3 (a i) (b j) (c k) * (⟪v i j k, u⟫ - ⟪v i' j k, u⟫)) := by
  have hA := C.a1 i i' j k j k hi.symm
  rw [← neg_sub, inner_neg_right, neg_lt_zero] at hA
  refine ⟨_, inv_pos.2 hA, ?_⟩
  have e := congrArg (fun x => ⟪x, u⟫) (cramer (a i) (b j) (c k) (v i j k - v i' j k))
  simp only [C.b0, C.c0, zero_smul, add_zero, real_inner_smul_left, inner_sub_left] at e
  rw [e, inv_mul_cancel_left₀ hA.ne']; rfl

/-- The view `u` in terms of the heights of a vertex and its three neighbors. -/
theorem norm_vertex (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (hk : k ≠ k') (u : ℝ³) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ⟪u, u⟫ = ⟪a i, u⟫ * (α * (⟪v i j k, u⟫ - ⟪v i' j k, u⟫)) +
      ⟪b j, u⟫ * (β * (⟪v i j k, u⟫ - ⟪v i j' k, u⟫)) + ⟪c k, u⟫ * (γ * (⟪v i j k, u⟫ - ⟪v i j k', u⟫)) := by
  obtain ⟨α, h1, e1⟩ := C.heightA hi j k u
  obtain ⟨β, h2, e2⟩ := C.rot.heightA hj k i u
  obtain ⟨γ, h3, e3⟩ := C.rot.rot.heightA hk i j u
  have D := C.det_ne i j k
  refine ⟨α, β, γ, h1, h2, h3, mul_left_cancel₀ D ?_⟩
  rw [det3_rot (a i) (b j) (c k)] at e2
  rw [← det3_rot (c k) (a i) (b j)] at e3
  rw [← norm_view, e1, e2, e3]; ring

/-- Two opposite corners of a face are not both peaks, unless the whole face is level. -/
theorem alt (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (k : Fin 2) {u : ℝ³}
    (h1 : ⟪v i' j k, u⟫ ≤ ⟪v i j k, u⟫) (h2 : ⟪v i j' k, u⟫ ≤ ⟪v i j k, u⟫)
    (h3 : ⟪v i' j k, u⟫ ≤ ⟪v i' j' k, u⟫) (h4 : ⟪v i j' k, u⟫ ≤ ⟪v i' j' k, u⟫) :
    ⟪v i' j k, u⟫ = ⟪v i j k, u⟫ ∧ ⟪v i j' k, u⟫ = ⟪v i j k, u⟫ ∧ ⟪v i' j' k, u⟫ = ⟪v i j k, u⟫ := by
  have D := C.det_ne i j k
  have key : ∀ i₁ j₁ w, ⟪v i₁ j₁ k, w⟫ - ⟪v i j k, w⟫ = ⟪a i, v i₁ j₁ k - v i j k⟫ * (det3 (b j) (c k) w / det3 (a i) (b j) (c k)) +
      ⟪b j, v i₁ j₁ k - v i j k⟫ * (det3 (c k) (a i) w / det3 (a i) (b j) (c k)) := by
    intro i₁ j₁ w
    have e := congrArg (fun x => ⟪x, w⟫) (cramer (a i) (b j) (c k) (v i₁ j₁ k - v i j k))
    simp only [C.c0, zero_smul, add_zero, real_inner_smul_left, inner_add_left] at e
    rw [inner_sub_left] at e
    field_simp
    rw [mul_comm, e]; rfl
  have hp := C.a1 i i' j k j k hi.symm
  have hq := C.b1 i j j' k i k hj.symm
  have hr := C.a1 i i' j k j' k hi.symm
  have hs := C.b1 i j j' k i' k hj.symm
  have m1 := C.a1 i' i j k j k hi
  have m2 := C.a1 i' i j k j' k hi
  have m3 := C.a0 i' j k j' k
  have k1 := key i' j (a i')
  have k2 := key i j' (a i')
  have k3 := key i' j' (a i')
  have l1 := key i' j u
  have l2 := key i j' u
  have l3 := key i' j' u
  rw [inner_sub_right] at m1 m2 m3
  simp only [C.a0, C.b0, zero_mul, zero_add, add_zero, real_inner_comm (a i')] at k1 k2 k3 l1 l2 l3
  generalize ⟪a i, v i' j k - v i j k⟫ = p at *
  generalize ⟪b j, v i j' k - v i j k⟫ = q at *
  generalize ⟪a i, v i' j' k - v i j k⟫ = r at *
  generalize ⟪b j, v i' j' k - v i j k⟫ = s at *
  generalize det3 (b j) (c k) (a i') / det3 (a i) (b j) (c k) = X' at *
  generalize det3 (c k) (a i) (a i') / det3 (a i) (b j) (c k) = Y' at *
  generalize det3 (b j) (c k) u / det3 (a i) (b j) (c k) = X at *
  generalize det3 (c k) (a i) u / det3 (a i) (b j) (c k) = Y at *
  -- the fourth corner lies beyond the diagonal
  have hm : 0 < p * X' := by linarith
  have cv : p * q < q * r + s * p := by
    have hn : q * Y' < p * X' := by linarith
    have : s * p * (q * Y') < s * p * (p * X') := mul_lt_mul_of_pos_left hn (mul_pos_of_neg_of_neg hs hp)
    have e' : (p * q - q * r) * (p * X') = s * p * (q * Y') := by
      have : p * X' = r * X' + s * Y' := by linarith
      linear_combination (p * q) * this
    have : (p * q - q * r) * (p * X') < s * p * (p * X') := by rw [e']; exact this
    linarith [lt_of_mul_lt_mul_right this hm.le]
  have X0 : 0 ≤ X := nonneg_of_mul_nonpos_right (by linarith) hp
  have Y0 : 0 ≤ Y := nonneg_of_mul_nonpos_right (by linarith) hq
  have a1 : (-s) * Y ≤ (r - p) * X := by linarith
  have a2 : (-r) * X ≤ (s - q) * Y := by linarith
  have XZ : X = 0 := by
    by_contra hne
    have Xp := lt_of_le_of_ne X0 (Ne.symm hne)
    have b1 : 0 < (s - q) * Y := lt_of_lt_of_le (mul_pos (by linarith) Xp) a2
    have Yp : 0 < Y := lt_of_le_of_ne Y0 (by rintro rfl; simp at b1)
    have := mul_le_mul a1 a2 (mul_pos (by linarith) Xp).le (le_trans (mul_pos (by linarith) Yp).le a1)
    linarith only [this, mul_pos (mul_pos Xp Yp) (sub_pos.2 cv)]
  have YZ : Y = 0 := by
    by_contra hne
    have := mul_pos (neg_pos.2 hs) (lt_of_le_of_ne Y0 (Ne.symm hne))
    rw [XZ, mul_zero] at a1; linarith
  rw [XZ, YZ] at l3; rw [XZ] at l1; rw [YZ] at l2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Two visible faces.** Exactly the faces `a i` and `b j` are visible, and their common edge rises from `v i j k'` to
`v i j k`. If a neighbor of `v i j k'` on the rim is higher than it, the solid has an inward motion. -/
theorem two_pos (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (hk : k ≠ k') {u : ℝ³}
    (hd : 0 < det3 (a i) (b j) (c k)) (h1 : 0 < ⟪a i, u⟫) (h2 : ⟪a i', u⟫ < 0) (h3 : 0 < ⟪b j, u⟫)
    (h4 : ⟪b j', u⟫ < 0) (h5 : ⟪c k, u⟫ < 0) (h6 : ⟪c k', u⟫ < 0) (hL : ⟪v i j k', u⟫ < ⟪v i j k, u⟫)
    (hN : ⟪v i j k', u⟫ < ⟪v i j' k', u⟫ ∨ ⟪v i j k', u⟫ < ⟪v i' j k', u⟫) : HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp at h1
  have Qa : ⟪v i j' k, u⟫ ≤ ⟪v i j k, u⟫ → ⟪v i j k', u⟫ ≤ ⟪v i j' k', u⟫ → ⟪v i j' k, u⟫ ≤ ⟪v i j' k', u⟫ → False :=
    fun x1 x2 x3 => hL.ne (C.rot.alt hj hk i x1 hL.le x3 x2).2.1
  have Qb : ⟪v i' j k, u⟫ ≤ ⟪v i j k, u⟫ → ⟪v i j k', u⟫ ≤ ⟪v i' j k', u⟫ → ⟪v i' j k, u⟫ ≤ ⟪v i' j k', u⟫ → False :=
    fun x1 x2 x3 => hL.ne (C.rot.rot.alt hk hi j hL.le x1 x2 x3).1
  have Vl : ⟪v i j k, u⟫ ≤ ⟪v i j' k, u⟫ → ⟪v i j k, u⟫ ≤ ⟪v i' j k, u⟫ → False := by
    intro x1 x2
    obtain ⟨α, β, γ, p1, p2, p3, e⟩ := C.norm_vertex hi hj hk u
    have n0 := real_inner_self_pos.2 hu
    have t1 := mul_nonneg h1.le (mul_nonneg p1.le (sub_nonneg.2 x2))
    have t2 := mul_nonneg h3.le (mul_nonneg p2.le (sub_nonneg.2 x1))
    have t3 := mul_pos (neg_pos.2 h5) (mul_pos p3 (sub_pos.2 hL))
    linarith
  refine hasInwardMotion_of_unimodalOutline (r₀ := v i j' k) (r₁ := v i j' k') (r₂ := v i j k') (r₃ := v i' j k')
    (r₄ := v i' j k) (r₅ := v i j k) hu (by simp [C.inj, hi, hk, hi.symm, hj.symm, hk.symm])
    ((C.stepC i j' hk (C.det_two_bc hj hk hd)).rim h1 h4)
    ((C.stepB k' i hj (det_r (C.det_two_bc hj hk hd))).symm.rim h1 h6)
    ((C.stepA j k' hi (det_l (C.det_two_ac hi hk hd))).rim h3 h6)
    ((C.stepC i' j hk (C.det_two_ac hi hk hd)).symm.rim h3 h2)
    ((C.stepA j k hi.symm (det_l hd)).rim h3 h5)
    ((C.stepB k i hj.symm (det_r hd)).symm.rim h1 h5) ?_
  generalize ⟪v i j k, u⟫ = P at *
  generalize ⟪v i j k', u⟫ = L at *
  generalize ⟪v i j' k, u⟫ = M₂ at *
  generalize ⟪v i j' k', u⟫ = M₁ at *
  generalize ⟪v i' j k, u⟫ = N₂ at *
  generalize ⟪v i' j k', u⟫ = N₁ at *
  rcases hN with hN | hN <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x1 x2 x3 x4 <;>
    rcases le_total P M₂ with g | g <;> rcases le_total P N₂ with g' | g' <;>
    first
    | linarith
    | exact Vl (by linarith) (by linarith)
    | exact Qa (by linarith only [g, x4]) (by linarith) (by linarith only [x1])
    | exact Qb (by linarith) (by linarith) (by linarith)

theorem two (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (hk : k ≠ k') {u : ℝ³}
    (h1 : 0 < ⟪a i, u⟫) (h2 : ⟪a i', u⟫ < 0) (h3 : 0 < ⟪b j, u⟫)
    (h4 : ⟪b j', u⟫ < 0) (h5 : ⟪c k, u⟫ < 0) (h6 : ⟪c k', u⟫ < 0) (hL : ⟪v i j k', u⟫ < ⟪v i j k, u⟫)
    (hN : ⟪v i j k', u⟫ < ⟪v i j' k', u⟫ ∨ ⟪v i j k', u⟫ < ⟪v i' j k', u⟫) : IsLocallyRupert V := by
  rcases (C.det_ne i j k).lt_or_gt with hd | hd
  · refine _root_.Minimality.Frame.isLocallyRupert_neg V
      (C.neg.two_pos hi hj hk (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).isLocallyRupert
    · simp only [det3_neg₁, det3_neg₂, det3_neg₃]; linarith
    all_goals simpa only [inner_neg_neg]
  · exact (C.two_pos hi hj hk hd h1 h2 h3 h4 h5 h6 hL hN).isLocallyRupert

/-- **Three visible faces.** Exactly the faces `a i`, `b j`, `c k` are visible. -/
theorem three (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (hk : k ≠ k') {u : ℝ³}
    (h1 : 0 < ⟪a i, u⟫) (h2 : ⟪a i', u⟫ < 0) (h3 : 0 < ⟪b j, u⟫)
    (h4 : ⟪b j', u⟫ < 0) (h5 : 0 < ⟪c k, u⟫) (h6 : ⟪c k', u⟫ < 0)
    (h : UnimodalOutline ⟪v i j' k, u⟫ ⟪v i j' k', u⟫ ⟪v i j k', u⟫ ⟪v i' j k', u⟫ ⟪v i' j k, u⟫ ⟪v i' j' k, u⟫) :
    IsLocallyRupert V := by
  have pos : ∀ {V : Finset ℝ³} {v a b c} (_ : Cube V v a b c) {u : ℝ³}, 0 < det3 (a i) (b j) (c k) →
      0 < ⟪a i, u⟫ → ⟪a i', u⟫ < 0 → 0 < ⟪b j, u⟫ → ⟪b j', u⟫ < 0 → 0 < ⟪c k, u⟫ → ⟪c k', u⟫ < 0 →
      UnimodalOutline ⟪v i j' k, u⟫ ⟪v i j' k', u⟫ ⟪v i j k', u⟫ ⟪v i' j k', u⟫ ⟪v i' j k, u⟫ ⟪v i' j' k, u⟫ →
      HasInwardMotion V := by
    intro V v a b c C u hd h1 h2 h3 h4 h5 h6 h
    exact hasInwardMotion_of_unimodalOutline (by rintro rfl; simp at h1)
      (by simp [C.inj, hi, hj, hk, hj.symm, hk.symm])
      ((C.stepC i j' hk (C.det_two_bc hj hk hd)).rim h1 h4)
      ((C.stepB k' i hj (det_r (C.det_two_bc hj hk hd))).symm.rim h1 h6)
      ((C.stepA j k' hi (det_l (C.det_two_ac hi hk hd))).rim h3 h6)
      ((C.stepC i' j hk (C.det_two_ac hi hk hd)).symm.rim h3 h2)
      ((C.stepB k i' hj (det_r (C.det_two hi hj hd))).rim h5 h2)
      ((C.stepA j' k hi (det_l (C.det_two hi hj hd))).symm.rim h5 h4) h
  rcases (C.det_ne i j k).lt_or_gt with hd | hd
  · refine _root_.Minimality.Frame.isLocallyRupert_neg V (pos C.neg (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).isLocallyRupert
    · simp only [det3_neg₁, det3_neg₂, det3_neg₃]; linarith
    all_goals simpa only [inner_neg_neg]
  · exact (pos C hd h1 h2 h3 h4 h5 h6 h).isLocallyRupert

/-- `oneFace` with fewer names. -/
theorem one (C : Cube V v a b c) (hi : i ≠ i') (hj : j ≠ j') (k : Fin 2) {u : ℝ³} (h : 0 < ⟪c k, u⟫)
    (h1 : ⟪a i, u⟫ < 0) (h2 : ⟪a i', u⟫ < 0) (h3 : ⟪b j, u⟫ < 0) (h4 : ⟪b j', u⟫ < 0) : IsLocallyRupert V := by
  refine HasInwardMotion.isLocallyRupert ?_
  rcases (C.det_ne i j k).lt_or_gt with hd | hd
  · exact C.oneFace (t := 0) hi.symm hj k (C.det_flip' hi hd) (Or.inl h) (Or.inl (by linarith)) (Or.inl (by linarith))
      (Or.inl (by linarith)) (Or.inl (by linarith))
  · exact C.oneFace (t := 0) hi hj k hd (Or.inl h) (Or.inl (by linarith)) (Or.inl (by linarith))
      (Or.inl (by linarith)) (Or.inl (by linarith))

end Cube

end Minimality.CubeType
