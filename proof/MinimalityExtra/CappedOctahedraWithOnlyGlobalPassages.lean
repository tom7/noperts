module

public import MinimalityExtra
public import MinimalityExtra.SevenVertexTypes
public import MinimalityExtra.StrictSeptOnlyGlobal
public import MinimalityExtra.TypeOfFaces

/-!
# Octahedra with one cap that are Rupert only by global passages, away from the threefold family

The solid is `sept`, the seven points of `Strict7SeptIsRupert`.

* `IsSimilarToAThreefoldSolid.equilateral`: A solid of the family with seven vertices contains an equilateral triangle. `sept`, and all
  points near it, do not contain one (`eventually_no_equilateral`).
* `eventually_faces`: The points near `sept` have its faces.
* `cappedOctahedraWithOnlyGlobalPassagesOutsideTheThreefoldFamily`: With `strict7SeptHasOnlyGlobalPassages`, this gives the theorem.
* `notEveryCappedOctahedronIsLocallyRupertOrThreefold`: The consequence.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace OnlyGlobalCapped

open TypeOfFaces (det4_expand)

/-- A member with seven points contains three points with equal distances. -/
theorem _root_.MinimalityExtra.IsSimilarToAThreefoldSolid.equilateral {w : Fin 7 → ℝ³} (hw : Function.Injective w)
    (h : IsSimilarToAThreefoldSolid (univ.image w)) :
    ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ‖w i - w j‖ ^ 2 = ‖w j - w k‖ ^ 2 ∧ ‖w j - w k‖ ^ 2 = ‖w i - w k‖ ^ 2 := by
  obtain ⟨a, b, c, d', e', g, h⟩ := h
  obtain ⟨v, hv⟩ : ∃ v : Fin 7 → ℝ³, v = ![!₂[a, b, b], !₂[b, a, b], !₂[b, b, a], !₂[c, d', d'], !₂[d', c, d'], !₂[d', d', c], !₂[e', e', e']] := ⟨_, rfl⟩
  rw [← hv] at h
  have card : (univ.image w).card = (univ : Finset (Fin 7)).card := card_image_of_injective _ hw
  have e : univ.image w = univ.image fun i => g (v i) := h
  rw [e] at card
  have inj : Function.Injective fun i => g (v i) := fun a b hab =>
    Finset.card_image_iff.1 card (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab
  have mem : ∀ l, ∃ i, w i = g (v l) := fun l => by
    have := mem_image_of_mem (fun i => g (v i)) (mem_univ l)
    rw [← e] at this
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := mem 0
  obtain ⟨j, hj⟩ := mem 1
  obtain ⟨k, hk⟩ := mem 2
  have ne : ∀ {a b : Fin 7} {l m : Fin 7}, w a = g (v l) → w b = g (v m) → l ≠ m → a ≠ b := by
    rintro a b l m h1 h2 hlm rfl
    exact hlm (inj (h1.symm.trans h2))
  have d : ∀ y z : ℝ³, ‖g y - g z‖ ^ 2 = (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2 := fun y z => by
    rw [← dist_eq_norm, g.dist_map, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  refine ⟨i, j, k, ne hi hj (by decide), ne hj hk (by decide), ne hi hk (by decide), ?_, ?_⟩ <;>
    rw [hi, hj, hk, d, d] <;> simp [hv]

/-! ## The solid -/

/-- The seven points of `Strict7SeptIsRupert`. -/
noncomputable abbrev sept : Fin 7 → ℝ³ :=
  ![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]]

/-- The same points, in integers. -/
def septZ : Fin 7 → Fin 3 → ℤ :=
  ![![-896, 314, 311], ![314, -895, 312], ![315, 310, -897], ![662, 47, 55], ![40, 658, 58], ![44, 53, 654], ![-477, -487, -492]]

theorem sept_eq (i : Fin 7) (k : Fin 3) : sept i k = (septZ i k : ℝ) / 1000 := by
  fin_cases i <;> fin_cases k <;> norm_num [sept, septZ]

/-- The determinant of four points, in integers. -/
def detZ (a b c d : Fin 3 → ℤ) : ℤ := ((b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1)) * (d 0 - a 0) +
    ((b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2)) * (d 1 - a 1) + ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * (d 2 - a 2)

theorem det4_sept (a b c d : Fin 7) : Minimality.det4 (sept a) (sept b) (sept c) (sept d) = (detZ (septZ a) (septZ b) (septZ c) (septZ d) : ℝ) / 1000 ^ 3 := by
  rw [det4_expand]; simp only [sept_eq, detZ]; push_cast; ring

/-- The squared distance, in integers. -/
def distZ (i j : Fin 7) : ℤ := (septZ i 0 - septZ j 0) ^ 2 + (septZ i 1 - septZ j 1) ^ 2 + (septZ i 2 - septZ j 2) ^ 2

theorem dist_sept (i j : Fin 7) : ‖sept i - sept j‖ ^ 2 = (distZ i j : ℝ) / 1000 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sept_eq, distZ]
  push_cast; ring

set_option maxRecDepth 100000 in
theorem no_equilateral : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → distZ i j ≠ distZ j k ∨ distZ j k ≠ distZ i k := by decide +kernel

set_option maxRecDepth 100000 in
theorem faces_sept : ∀ f ∈ Simplicial.faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → detZ (septZ f.1) (septZ f.2.1) (septZ f.2.2) (septZ l) < 0 := by decide +kernel

/-- The solids near `sept` have its faces. -/
theorem eventually_faces : ∀ᶠ w : Fin 7 → ℝ³ in 𝓝 sept, ∀ f ∈ Simplicial.faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
    Minimality.det4 (w f.1) (w f.2.1) (w f.2.2) (w l) < 0 := by
  simp only [eventually_all]
  have key : ∀ f : Fin 7 × Fin 7 × Fin 7, f ∈ Simplicial.faces 4 → ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
      ∀ᶠ w : Fin 7 → ℝ³ in 𝓝 sept, Minimality.det4 (w f.1) (w f.2.1) (w f.2.2) (w l) < 0 := fun f hf l h1 h2 h3 => by
    have hc : Continuous fun w : Fin 7 → ℝ³ => Minimality.det4 (w f.1) (w f.2.1) (w f.2.2) (w l) := by
      simp only [det4_expand]; fun_prop
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    change Minimality.det4 (sept f.1) (sept f.2.1) (sept f.2.2) (sept l) < 0
    rw [det4_sept]
    exact div_neg_of_neg_of_pos (by exact_mod_cast faces_sept f hf l h1 h2 h3) (by norm_num)
  exact fun f hf l h1 h2 h3 => key f hf l h1 h2 h3

theorem eventually_no_equilateral : ∀ᶠ w : Fin 7 → ℝ³ in 𝓝 sept, ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
    ‖w i - w j‖ ^ 2 ≠ ‖w j - w k‖ ^ 2 ∨ ‖w j - w k‖ ^ 2 ≠ ‖w i - w k‖ ^ 2 := by
  simp only [eventually_all]
  intro i j k h1 h2 h3
  have hc : ∀ a b : Fin 7, Continuous fun w : Fin 7 → ℝ³ => ‖w a - w b‖ ^ 2 := fun a b => by fun_prop
  have ne : ∀ {a b c d : Fin 7}, distZ a b ≠ distZ c d → ‖sept a - sept b‖ ^ 2 ≠ ‖sept c - sept d‖ ^ 2 := fun h e => h (by
    rw [dist_sept, dist_sept, div_left_inj₀ (by norm_num)] at e; exact_mod_cast e)
  rcases no_equilateral i j k h1 h2 h3 with h | h
  · exact (((hc i j).continuousAt.ne_iff_eventually_ne (hc j k).continuousAt).1 (ne h)).mono fun _ h => .inl h
  · exact (((hc j k).continuousAt.ne_iff_eventually_ne (hc i k).continuousAt).1 (ne h)).mono fun _ h => .inr h

/-- The points of a solid with the faces of an octahedron with one cap are different. -/
theorem injective_of_neg {w : Fin 7 → ℝ³} (h : ∀ f ∈ Simplicial.faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
    Minimality.det4 (w f.1) (w f.2.1) (w f.2.2) (w l) < 0) : Function.Injective w := by
  intro i j e
  by_contra hij
  obtain ⟨f, hf, h1, h2, h3, h4⟩ := (by decide : ∀ i j : Fin 7, i ≠ j → ∃ f ∈ Simplicial.faces 4, (i = f.1 ∨ i = f.2.1 ∨ i = f.2.2) ∧ j ≠ f.1 ∧ j ≠ f.2.1 ∧ j ≠ f.2.2) i j hij
  have := h f hf j h2 h3 h4
  rw [← e] at this
  refine this.ne ?_
  rcases h1 with rfl | rfl | rfl <;> rw [det4_expand] <;> ring

theorem isCappedOctahedron_of_neg {w : Fin 7 → ℝ³} (h : ∀ f ∈ Simplicial.faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
    Minimality.det4 (w f.1) (w f.2.1) (w f.2.2) (w l) < 0) : IsCappedOctahedron (univ.image w) := by
  have ht : Simplicial.HasType 4 w := .inr fun f hf l h1 h2 h3 => by
    have := h f hf l h1 h2 h3
    rw [det4_expand] at this ⊢
    simp only [PiLp.neg_apply]; linarith
  have := ht.hasFaces (injective_of_neg h)
  unfold IsCappedOctahedron; convert this using 1; decide

/-- All points near `sept`. -/
theorem near : ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - sept i‖ < ε) →
    IsCappedOctahedron (univ.image w) ∧ ¬ IsSimilarToAThreefoldSolid (univ.image w) ∧ IsRupert (univ.image w) ∧ ¬ IsLocallyRupert (univ.image w) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_faces.and eventually_no_equilateral)
  obtain ⟨δ, hδ, h'⟩ := strict7SeptHasOnlyGlobalPassages
  refine ⟨min ε δ, lt_min hε hδ, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := h (y := w) ((dist_pi_lt_iff hε).2 fun i => by rw [dist_eq_norm]; exact (hw i).trans_le (min_le_left _ _))
  refine ⟨isCappedOctahedron_of_neg h1, fun hF => ?_, h' w fun i => (hw i).trans_le (min_le_right _ _)⟩
  obtain ⟨i, j, k, n1, n2, n3, e1, e2⟩ := hF.equilateral (injective_of_neg h1)
  exact (h2 i j k n1 n2 n3).elim (· e1) (· e2)

end OnlyGlobalCapped

theorem cappedOctahedraWithOnlyGlobalPassagesOutsideTheThreefoldFamily : CappedOctahedraWithOnlyGlobalPassagesOutsideTheThreefoldFamily :=
  OnlyGlobalCapped.near

theorem notEveryCappedOctahedronIsLocallyRupertOrThreefold : NotEveryCappedOctahedronIsLocallyRupertOrThreefold := by
  intro h
  obtain ⟨ε, hε, k⟩ := cappedOctahedraWithOnlyGlobalPassagesOutsideTheThreefoldFamily
  obtain ⟨h1, h2, -, h4⟩ := k _ fun i => by rw [sub_self, norm_zero]; exact hε
  exact (h _ h1).elim h4 h2

end MinimalityExtra
