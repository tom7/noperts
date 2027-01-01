module

public import MinimalityExtra.CappedOctahedron.Statements15
public import ProofOfMinimalityExtra

/-!
# Octahedra with one cap: the normal form, and the symmetries

* `Chart p q n c`: The solid `tipAndTwoTriangles p q` has the tip `0`, its neighbors `B l = p l`, and the vertices `A i = ∑ m, q i m • p m`, with the nine faces around the
  tip. `n i l` is the product of `p l` with the outer normal of the face `B i`, `A j`, `A k`, scaled such that `n i i = 1`. `c i` is the piercing number of `A i`.
* `exists_chart`: Every octahedron with one cap is a translate of such a solid.
* `HasAtMostOneMirror`, `threefold_of_symmetries`: A solid of this type that is not locally Rupert has at most one symmetry, a mirror, or it is in the family.
* `IsNearTheSeptopertFamily`, `rupert_or_threefold_of_near`: The neighborhood of the family with the proved radius.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedOctahedronCases

open MinimalityExtra
open MinimalityExtra.TipPiercing (Coordinates Solid Cap comb pts image_pts Shape)
open MinimalityExtra.SevenVertexSymmetries (nb exists_perm ext_cap)

/-! ## The normal form -/

/-- The solid `tipAndTwoTriangles p q` is an octahedron with a cap, with the tip `0`: the nine faces around the tip, in terms of the coordinates `q`. Then the tenth face `A 0`, `A 1`, `A 2` is a
face, too. `n i l` is the product of `p l` with the outer normal of the face `B i`, `A j`, `A k` (with `n i i = 1`), and `c i` is the piercing number of `A i`. -/
structure Chart (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop where
  independent : LinearIndependent ℝ p
  faces : HasFacesAroundTheTip q n c

theorem outer {x : Fin 7 → ℝ³} {s : Finset (Fin 7)} (h : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ s → φ (x i) = 0) ∧ (i ∉ s → φ (x i) < 0)) : ∃ m, IsOuterNormal x s m := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨m, hm⟩ := ThirdTurnMirrors.exists_normal φ
  refine ⟨m, fun i hi j => ?_⟩
  have := hm (x j) (x i)
  rw [inner_sub_right, (h i).1 hi, sub_zero] at this
  exact ⟨fun hj => by linarith [(h j).1 hj], fun hj => by linarith [(h j).2 hj]⟩

theorem det3_same (a b c : ℝ³) : MinimalityExtra.det3 a b c = Minimality.det3 a b c := by rw [Minimality.det3_expand]; rfl

/-- The solid with the tip `x 6` in the chart. -/
theorem chart_of_faces {x : Fin 7 → ℝ³} (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) :
    ∃ p q n c, univ.image x = (tipAndTwoTriangles p q).image (fun y => x 6 + y) ∧ Chart p q n c := by
  obtain ⟨q, hq⟩ := TipPiercing.exists_coordinates fun s hs => h s (by simp only [mem_insert, mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := TipPiercing.exists_solid h hq
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨⟨R0, R1, R2⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.excess
  have e : ∀ {s : Finset (Fin 7)} {m : ℝ³} {i j : Fin 7}, IsOuterNormal x s m → i ∈ s → j ∈ s → ⟪m, x i - x 6⟫ = 1 → ⟪m, x j - x 6⟫ = 1 := fun h hi hj h1 => (TipPiercing.same h hi hj).trans h1
  have l : ∀ {s : Finset (Fin 7)} {m : ℝ³} {i j : Fin 7}, IsOuterNormal x s m → i ∈ s → j ∉ s → ⟪m, x i - x 6⟫ = 1 → ⟪m, x j - x 6⟫ < 1 := fun h hi hj h1 => (TipPiercing.less h hi hj).trans_eq h1
  have g01 := l H.g0 (i := 0) (j := 1) (by decide) (by decide) H.ng0
  have g02 := l H.g0 (i := 0) (j := 2) (by decide) (by decide) H.ng0
  have g03 := l H.g0 (i := 0) (j := 3) (by decide) (by decide) H.ng0
  have g04 := e H.g0 (i := 0) (j := 4) (by decide) (by decide) H.ng0
  have g05 := e H.g0 (i := 0) (j := 5) (by decide) (by decide) H.ng0
  have g10 := l H.g1 (i := 1) (j := 0) (by decide) (by decide) H.ng1
  have g12 := l H.g1 (i := 1) (j := 2) (by decide) (by decide) H.ng1
  have g13 := e H.g1 (i := 1) (j := 3) (by decide) (by decide) H.ng1
  have g14 := l H.g1 (i := 1) (j := 4) (by decide) (by decide) H.ng1
  have g15 := e H.g1 (i := 1) (j := 5) (by decide) (by decide) H.ng1
  have g20 := l H.g2 (i := 2) (j := 0) (by decide) (by decide) H.ng2
  have g21 := l H.g2 (i := 2) (j := 1) (by decide) (by decide) H.ng2
  have g23 := e H.g2 (i := 2) (j := 3) (by decide) (by decide) H.ng2
  have g24 := e H.g2 (i := 2) (j := 4) (by decide) (by decide) H.ng2
  have g25 := l H.g2 (i := 2) (j := 5) (by decide) (by decide) H.ng2
  rw [H.a0, comb] at g03 g13 g23
  rw [H.a1, comb] at g04 g14 g24
  rw [H.a2, comb] at g05 g15 g25
  have hD : MinimalityExtra.det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 := H.det_ne
  refine ⟨![x 0 - x 6, x 1 - x 6, x 2 - x 6], q, fun i l => ⟪g i, (![x 0 - x 6, x 1 - x 6, x 2 - x 6] : Fin 3 → ℝ³) l⟫, fun i => q i i / (∑ j, q i j - 1), ?_, ParallelTriangles.linearIndependent_of_det3 hD, ?_⟩
  · rw [← image_pts, image_image]
    refine image_congr fun i _ => ?_
    have : x i - x 6 = pts ![x 0 - x 6, x 1 - x 6, x 2 - x 6] q i := by
      fin_cases i
      · rfl
      · rfl
      · rfl
      · refine H.a0.trans ?_; simp [pts, Fin.sum_univ_three]
      · refine H.a1.trans ?_; simp [pts, Fin.sum_univ_three]
      · refine H.a2.trans ?_; simp [pts, Fin.sum_univ_three]
      · exact sub_self _
    rw [Function.comp, ← this, add_sub_cancel]
  · have S : ∀ i, 0 < ∑ j, q i j - 1 := by intro i; rw [Fin.sum_univ_three]; fin_cases i <;> assumption
    refine ⟨?_, fun i => div_pos ?_ (S i), fun i => div_mul_cancel₀ _ (S i).ne', fun i l hil => ?_, ?_, fun i l hil => ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> assumption
    · fin_cases i <;> assumption
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (S i)]
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
    · intro i; fin_cases i
      exacts [H.ng0, H.ng1, H.ng2]
    · simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | (refine ⟨by assumption, ?_⟩; simp; linarith)
    · intro i
      simp only [Fin.sum_univ_three]
      fin_cases i <;> (simp; linarith)

theorem exists_chart {V : Finset ℝ³} (hV : IsCappedOctahedron V) : ∃ (v : ℝ³) (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ), V = (tipAndTwoTriangles p q).image (fun y => v + y) ∧ Chart p q n c := by
  obtain ⟨x, -, rfl, H⟩ := hV
  obtain ⟨p, q, n, c, h1, h2⟩ := chart_of_faces (x := x) fun s hs => outer (H s (by
    simp only [mem_insert, mem_singleton, List.mem_cons] at hs ⊢; tauto))
  exact ⟨x 6, p, q, n, c, h1, h2⟩

theorem Chart.det {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Chart p q n c) : Minimality.det3 (p 0) (p 1) (p 2) ≠ 0 := by
  rw [← det3_same]
  exact DistortedTriangle.det3_ne_zero_of_distinct (i := 0) (j := 1) (k := 2) S.independent (by decide) (by decide) (by decide)

/-- Four of the points span a tetrahedron. -/
theorem exists_det {V : Finset ℝ³} (hV : IsCappedOctahedron V) : ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V, Minimality.det3 (b - a) (c - a) (d - a) ≠ 0 := by
  obtain ⟨v, p, q, n, c, rfl, S⟩ := exists_chart hV
  have m : ∀ {y}, y ∈ tipAndTwoTriangles p q → v + y ∈ (tipAndTwoTriangles p q).image fun y => v + y := fun h => mem_image_of_mem _ h
  refine ⟨v + 0, m (by simp [tipAndTwoTriangles]), v + p 0, m (by simp [tipAndTwoTriangles]), v + p 1, m (by simp [tipAndTwoTriangles]), v + p 2, m (by simp [tipAndTwoTriangles]), ?_⟩
  simpa using S.det

theorem solid {V : Finset ℝ³} (hV : IsCappedOctahedron V) : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := exists_det hV
  exact MirrorSection.interior_nonempty_of_det ha hb hc hd h

/-! ## Translations -/

theorem isCappedOctahedron_translate {V : Finset ℝ³} (v : ℝ³) (h : IsCappedOctahedron (V.image fun y => v + y)) : IsCappedOctahedron V := by
  obtain ⟨x, hinj, e, H⟩ := h
  refine ⟨fun i => -v + x i, fun i j h => hinj (add_left_cancel h), ?_, fun f hf => ?_⟩
  · have : univ.image (fun i => -v + x i) = (univ.image x).image fun y => -v + y := by rw [image_image]; rfl
    rw [this, e, image_image]
    exact (image_congr fun y _ => neg_add_cancel_left v y).trans image_id
  · obtain ⟨φ, h⟩ := H f hf
    refine ⟨φ.comp ((AffineEquiv.constVAdd ℝ ℝ³ v).toAffineMap), fun i => ?_⟩
    have : φ.comp ((AffineEquiv.constVAdd ℝ ℝ³ v).toAffineMap) (-v + x i) = φ (x i) := by simp
    rw [this]; exact h i

theorem threefold_translate {V : Finset ℝ³} (v : ℝ³) (h : IsSimilarToAThreefoldSolid V) : IsSimilarToAThreefoldSolid (V.image fun y => v + y) := by
  obtain ⟨a, b, c, d, e, g, rfl⟩ := h
  refine ⟨a, b, c, d, e, g.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ v), ?_⟩
  rw [image_image]; rfl

/-! ## Symmetries -/

/-- A symmetric solid with the faces of the Septopert that is not locally Rupert is a member of the family. -/
theorem threefold_of_symmetric {a : ℝ³} {p q : Fin 3 → ℝ³} (h : IsSymmetricSeptopertType a p q) (hL : ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2}) :
    IsSimilarToAThreefoldSolid {a, p 0, p 1, p 2, q 0, q 1, q 2} := by
  obtain ⟨⟨x, z, m⟩, -, s, g, -, e⟩ := symmetricNopertsLieInRegion a p q h hL
  refine ⟨-(s * m), s, s * (2 * x - m * z), s * (z + x * (1 - m)), 0, g, ?_⟩
  have : ({a, p 0, p 1, p 2, q 0, q 1, q 2} : Finset ℝ³) = univ.image (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) := by
    ext y; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ, eq_comm (a := y)]
    simp; tauto
  rw [this]
  refine image_congr fun i _ => ?_
  rw [e i]
  refine congrArg g ?_
  ext j
  fin_cases i <;> fin_cases j <;> simp [symmetricSeptopert]

theorem card_le {V : Finset ℝ³} (hV : IsCappedOctahedron V) : V.card ≤ 7 := by
  obtain ⟨x, -, rfl, -⟩ := hV
  exact card_image_le.trans (by simp)

theorem threefold_of_turn {V : Finset ℝ³} (hV : IsCappedOctahedron V) (hL : ¬ IsLocallyRupert V)
    (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) (hg : ∀ v ∈ V, g v ∈ V) (h2 : ∃ v ∈ V, g (g v) ≠ v) : IsSimilarToAThreefoldSolid V := by
  obtain ⟨a, p, q, rfl, h⟩ := nopertWithThirdTurnHasMirrors V g (card_le hV) (solid hV) hL hg h2
  exact threefold_of_symmetric h hL

/-- **Symmetries.** A solid of this type that is not locally Rupert is in the family, or it has at most one symmetry, a mirror. -/
theorem threefold_of_symmetries {V : Finset ℝ³} (hV : IsCappedOctahedron V) (hL : ¬ IsLocallyRupert V)
    (hF : ¬ IsSimilarToAThreefoldSolid V) : HasAtMostOneMirror V := by
  have inv : ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ V, g v ∈ V) → ∀ v ∈ V, g (g v) = v := fun g hg v hv => by
    by_contra h
    exact hF (threefold_of_turn hV hL g hg ⟨v, hv, h⟩)
  refine ⟨inv, fun g h hg hh ⟨v, hv, gv⟩ ⟨w, hw, hw'⟩ => ?_⟩
  obtain ⟨x, hinj, rfl, H⟩ := hV
  have lab : ∀ f : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ univ.image x, f v ∈ univ.image x) → f (x 6) = x 6 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, f (x (nb i)) = x (nb (σ i)) := fun f hf =>
    exists_perm H hinj f fun i => by
      obtain ⟨j, -, hj⟩ := mem_image.1 (hf _ (mem_image_of_mem x (mem_univ i)))
      exact ⟨j, hj.symm⟩
  have m : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  have inj : ∀ {i j : Fin 3}, x (nb i) = x (nb j) → i = j := fun e => SevenVertexSymmetries.nb_injective (hinj e)
  obtain ⟨g6, σ, hσ⟩ := lab g hg
  obtain ⟨h6, τ, hτ⟩ := lab h hh
  have s1 : ∀ i, σ (σ i) = i := fun i => inj (by rw [← hσ, ← hσ]; exact inv g hg _ (m _))
  have t1 : ∀ i, τ (τ i) = i := fun i => inj (by rw [← hτ, ← hτ]; exact inv h hh _ (m _))
  have st : ∀ i, σ (τ (σ (τ i))) = i := fun i => inj (by
    rw [← hσ, ← hτ, ← hσ, ← hτ]
    exact inv (g.comp h) (fun v hv => hg _ (hh v hv)) _ (m _))
  have ne : ∀ (f : ℝ³ →ᵃⁱ[ℝ] ℝ³) (ρ : Equiv.Perm (Fin 3)), f (x 6) = x 6 → (∀ i, f (x (nb i)) = x (nb (ρ i))) → (∃ v ∈ univ.image x, f v ≠ v) → ¬ ∀ i, ρ i = i := fun f ρ f6 hf ⟨v, _, hv⟩ hρ => by
    have := ext_cap H (f := f.toAffineMap) (g := AffineMap.id ℝ ℝ³) f6 fun i => by change f _ = _; rw [hf, hρ]; rfl
    exact hv (congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => a v) this)
  have key : ∀ σ τ : Equiv.Perm (Fin 3), (∀ i, σ (σ i) = i) → (∀ i, τ (τ i) = i) → (∀ i, σ (τ (σ (τ i))) = i) → (¬ ∀ i, σ i = i) → (¬ ∀ i, τ i = i) → ∀ i, σ i = τ i := by decide +kernel
  have e := key σ τ s1 t1 st (ne g σ g6 hσ ⟨v, hv, gv⟩) (ne h τ h6 hτ ⟨w, hw, hw'⟩)
  have := ext_cap H (f := g.toAffineMap) (g := h.toAffineMap) (g6.trans h6.symm) fun i => by change g _ = h _; rw [hσ, hτ, e]
  exact fun y _ => congrArg (fun a : ℝ³ →ᵃ[ℝ] ℝ³ => a y) this

/-! ## Near the family -/

/-- **Near the family**, a solid of this type is Rupert or in the family. -/
theorem rupert_or_threefold_of_near {V : Finset ℝ³} (hV : IsCappedOctahedron V) (h : IsNearTheSeptopertFamily V) : IsRupert V ∨ IsSimilarToAThreefoldSolid V := by
  obtain ⟨a, p, q, h1, h2, w, rfl, hw⟩ := h
  by_cases hL : IsLocallyRupert (univ.image w)
  · exact .inl (locallyRupertIsRupert _ hL)
  refine (symmetricNopertsAreUniqueWithin a p q h1 h2 w hw).imp_right fun ⟨g, hg⟩ => ?_
  let ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm
  have hρ : ∀ y k, ρ y k = y (finRotate 3 k) := fun y k => by simp [ρ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  let G : ℝ³ →ᵃⁱ[ℝ] ℝ³ := (g.symm.toAffineIsometry.comp ρ.toLinearIsometry.toAffineIsometry).comp g.toAffineIsometry
  have hG : ∀ y, G y = g.symm (ρ (g y)) := fun _ => rfl
  refine threefold_of_turn hV hL G ?_ ?_
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj⟩ := hg (finRotate 3) i
    refine mem_image.2 ⟨j, mem_univ _, ?_⟩
    rw [hG, eq_comm, g.symm_apply_eq]
    ext k; rw [hρ]; exact hj k
  · by_contra hc
    push Not at hc
    have fixed : ∀ v ∈ univ.image w, g v 0 = g v 1 ∧ g v 1 = g v 2 := fun v hv => by
      have e := hc v hv
      rw [hG, hG, g.apply_symm_apply, g.symm_apply_eq] at e
      have e' : ∀ k, g v (finRotate 3 (finRotate 3 k)) = g v k := fun k => by rw [← hρ, ← hρ, e]
      have e0 := e' 0
      have e1 := e' 1
      rw [show finRotate 3 (finRotate 3 0) = 2 by decide] at e0
      rw [show finRotate 3 (finRotate 3 1) = 0 by decide] at e1
      exact ⟨e1, e1.symm.trans e0.symm⟩
    -- All points are on one line, so the solid is flat.
    let n : ℝ³ := g.linearIsometryEquiv.symm !₂[1, -1, 0]
    have hn : ∀ y ∈ univ.image w, ∀ z ∈ univ.image w, ⟪n, y - z⟫ = 0 := fun y hy z hz => by
      have : ⟪g.linearIsometryEquiv n, g.linearIsometryEquiv (y - z)⟫ = ⟪n, y - z⟫ := g.linearIsometryEquiv.inner_map_map _ _
      rw [← this, g.linearIsometryEquiv.apply_symm_apply, show g.linearIsometryEquiv (y - z) = g y - g z from g.toAffineEquiv.linear.map_sub y z ▸ by
        have := g.map_vsub y z; simpa using this]
      rw [SameShadow.inner_eq_coords]
      simp [(fixed y hy).1, (fixed z hz).1]
    have : n = 0 := by
      have m : w 0 ∈ univ.image w := mem_image_of_mem _ (mem_univ _)
      exact MirrorPlaneView.eq_zero_of_flat (solid hV) fun v hv => hn v hv _ m
    have : (!₂[1, -1, 0] : ℝ³) = 0 := by rw [← g.linearIsometryEquiv.apply_symm_apply !₂[1, -1, 0]]; exact (congrArg _ this).trans (map_zero _)
    simpa using congrArg (fun y : ℝ³ => y 0) this

end MinimalityExtra.CappedOctahedronCases

end
