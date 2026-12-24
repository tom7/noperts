module

public import Simplicial.Nopert
public import Simplicial.Type30Rupert
public import Simplicial.Type31Rupert
public import Simplicial.Type32Rupert
public import Simplicial.Type33Rupert
public import Simplicial.Type34Nopert
public import Simplicial.NearSeptopert

@[expose] public section

/-!
# Which 7-vertex solids are noperts? (work in progress)

Goal: every nopert with at most seven points is similar to a member of the Septopert family
(`isNopert_card_seven_inFamily`).

`Minimality.lean` proves that such a nopert has only triangular faces.
`IsNopert.exists_simplicialType` (`Simplicial/Nopert.lean`) proves that it then has one of the
five types 30 to 34 of `Simplicial/Types.lean`. Types 31 and 32 are proved: every such solid has a
triangular shadow (`Simplicial/TriangularShadow.lean`). What remains is stated, one file per type, and
is OPEN (`sorry`):

* `isRupert_type30`, `isRupert_type33`: every solid of these types is Rupert;
* `inFamily_type34`: a nopert of type 34 is in the family.

`nearSeptopert`, also open, is a milestone for type 34. The goal implies it
(`nearSeptopert_of_goal`), and the assembly does not use it.

`goal_of_types` is the assembly, with the open statements as hypotheses. It has no `sorry`.
-/

namespace Simplicial

/-- The goal: every nopert with at most seven points is similar to a member of the family. -/
def Goal : Prop := ∀ V : Finset ℝ³, V.card ≤ 7 → IsNopert V → InFamily V

/-- **The assembly**: the goal follows from the statements about the five types. -/
theorem goal_of_types
    (h30 : ∀ x, OrientedFaces 0 x → IsRupert (Finset.univ.image x))
    (h31 : ∀ x, OrientedFaces 1 x → IsRupert (Finset.univ.image x))
    (h32 : ∀ x, OrientedFaces 2 x → IsRupert (Finset.univ.image x))
    (h33 : ∀ x, OrientedFaces 3 x → IsRupert (Finset.univ.image x))
    (h34 : ∀ x, OrientedFaces 4 x → ¬ IsRupert (Finset.univ.image x) →
      InFamily (Finset.univ.image x)) : Goal := by
  classical
  intro V hcard hN
  -- each type, for a solid in the normal form
  have key : ∀ (k : Fin 5) (x : Fin 7 → ℝ³), OrientedFaces k x →
      ¬ IsRupert (Finset.univ.image x) → InFamily (Finset.univ.image x) := by
    intro k x hx hR
    fin_cases k
    · exact absurd (h30 x hx) hR
    · exact absurd (h31 x hx) hR
    · exact absurd (h32 x hx) hR
    · exact absurd (h33 x hx) hR
    · exact h34 x hx hR
  obtain ⟨k, x, -, rfl, hx | hx⟩ := hN.exists_simplicialType hcard
  · exact key k x hx hN.2
  · -- the mirror image is in the normal form
    have himg : Finset.univ.image (fun i => -x i) = (Finset.univ.image x).image Neg.neg := by
      rw [Finset.image_image]; rfl
    have hR : ¬ IsRupert (Finset.univ.image fun i => -x i) := by
      rw [himg]
      exact fun h => hN.2 (Minimality.Frame.isRupert_neg _ h)
    have h := (himg ▸ key k _ hx hR : InFamily ((Finset.univ.image x).image Neg.neg)).neg
    rw [Finset.image_image, neg_comp_neg, Finset.image_id] at h
    exact h

/-- The goal implies the milestone near the Septopert. -/
theorem nearSeptopert_of_goal (h : Goal) : NearSeptopert := by
  classical
  obtain ⟨ε, hε, hsol⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 7 → ℝ³,
      (∀ i, ‖x i - ofInt (sample 4) i‖ < ε) →
      0 < Minimality.det4 (x 0) (x 6) (x 1) (x 2) := by
    have hc : Continuous fun x : Fin 7 → ℝ³ => Minimality.det4 (x 0) (x 6) (x 1) (x 2) := by
      simp only [Minimality.Classify.det4_eq]
      fun_prop
    have h0 := orientedFaces_sample 4 (0, 6, 1) (by decide) 2 (by decide) (by decide) (by decide)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (lt_mem_nhds h0))
    refine ⟨ε, hε, fun x hx => hball ?_⟩
    rw [dist_pi_lt_iff hε]
    exact fun i => by rw [dist_eq_norm]; exact hx i
  refine ⟨ε, hε, fun x hx hR => h _ ?_ ⟨fun hcop => ?_, hR⟩⟩
  · exact Finset.card_image_le.trans (by simp)
  · have hd := hsol x hx
    refine Noperts.not_coplanar_of_det3_ne_zero (V := Finset.univ.image x) (a := x 0) (b := x 6)
      (c := x 1) (d := x 2) (by simp) (by simp) (by simp) (by simp) ?_ hcop
    refine ne_of_gt (lt_of_lt_of_eq hd ?_)
    rw [Minimality.Classify.det4_eq, Noperts.det3, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.sub_apply]
    ring

end Simplicial

/-- **The goal**, from the open statements: every nopert with at most seven points is similar to a
member of the Septopert family. The proof has no `sorry` of its own but uses the three of
`Simplicial/Type30Rupert.lean`, `Type33Rupert.lean` and `Type34Nopert.lean`. -/
theorem isNopert_card_seven_inFamily : Simplicial.Goal :=
  Simplicial.goal_of_types (fun _ => Simplicial.isRupert_type30)
    (fun _ => Simplicial.isRupert_type31) (fun _ => Simplicial.isRupert_type32)
    (fun _ => Simplicial.isRupert_type33) (fun _ => Simplicial.inFamily_type34)

end
