module

public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.RightAngledTip.ReorderEdges
public import MinimalityExtra.RightAngledTip.SecondHeightHigh
public import MinimalityExtra.RightAngledTip.Views
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# A right-angled tip with one nonpositive product

`RightTip.products_pos`: if a solid of the type of the Septopert has right angles at the tip and coordinates below one, and if it is not locally Rupert, then the six products of the normals with the edges at the tip are positive. `exists_rightTip` translates the conditions for the coefficients of `tipAndTwoTriangles`.
The last step is a statement about real numbers, `Numbers.leftIsPositive` in `SecondHeightHigh`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.NonpositiveProduct

open TipPiercing
open Below (prod)

variable {x : Fin 7 → ℝ³} {q b : Fin 3 → Fin 3 → ℝ} {g : Fin 3 → ℝ³} {W c h : Fin 3 → ℝ} {p : Fin 3 → ℝ³}

/-- **All six products are positive** for a solid that is not locally Rupert. Why: Otherwise there is an order of the edges for which the view from `x j` to `x (3 + i)` has a positive first product. Then the view from `x k` to `x (3 + j)` works. -/
theorem RightTip.products_pos (R : RightTip x q g W) {i j : Fin 3} (hij : i ≠ j) : 0 < prod x g i j := by
  by_contra! b0
  obtain ⟨i, j, k, hij, hjk, hik, sign, up⟩ := R.exists_order hij b0
  rcases le_or_gt (q i j) (q k j) with xs | sx
  · exact R.large hij hjk hik sign up xs
  have Wj := R.letters.length j
  obtain ⟨w, hw⟩ : ∃ w, W i = w * W j := ⟨W i / W j, by field_simp⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, W k = τ * W j := ⟨W k / W j, by field_simp⟩
  have F := R.facts hij hjk hik sign up sx hw hτ
  exact R.not_both hij hjk hik sign up hw hτ F.first (F.second Numbers.leftIsPositive)

/-- The solid `tipAndTwoTriangles p q` satisfies the hypotheses in `RightTip`, if it is not locally Rupert. The products with the normals are the numbers `b`. -/
theorem exists_rightTip (hp : LinearIndependent ℝ p) (S : HasFacesAroundTheTip q b c) (hh : ∀ l, h l < 1 ∧ ∑ m, h m * q l m = 1) (perp : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (below : ∀ l m, l ≠ m → q l m < 1)
    (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) : ∃ g, RightTip (pts p q) q g (fun l => ‖p l‖ ^ 2) ∧ ∀ i j, prod (pts p q) g i j = b i j := by
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := S
  obtain ⟨t, f, g, H, hb, -⟩ := TipPiercing.Shape.solid ⟨s1, s2, s3, s4, s5, s6, s7⟩ hD
  obtain ⟨m, hm, -, -⟩ := exists_top hD hh
  have e : ∀ l, ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6 = p l := by
    intro l; fin_cases l <;> simp [pts]
  have e' : ∀ l, ![pts p q 3, pts p q 4, pts p q 5] l - pts p q 6 = ∑ j, q l j • p j := by
    intro l; fin_cases l <;> simp [pts]
  refine ⟨g, ⟨?_, fun l => ?_, below, fun l n hn => ?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_⟩, fun i j => ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, H.t0⟩, ⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f0⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g1⟩, ⟨_, H.g2⟩, ⟨m, hm⟩]
  · simp only [e, e']
  · rw [e, e]; exact perp l n hn
  · rw [e]
  · fin_cases l
    exacts [H.g0, H.g1, H.g2]
  · rw [e, hb, s5]
  · rw [image_pts]; exact hN
  · unfold prod; rw [e, hb]

/-- **A right-angled tip with a nonpositive product is locally Rupert.** -/
theorem _root_.MinimalityExtra.rightTipWithNonpositiveProductLocally : RightTipWithNonpositiveProductLocally := by
  intro p q b c h i j hp S hh perp below b0
  by_contra hN
  obtain ⟨g, R, hb⟩ := exists_rightTip hp S hh perp below hN
  have hij : i ≠ j := by
    rintro rfl
    linarith [S.2.2.2.2.1 i]
  linarith [R.products_pos hij, hb i j]

end MinimalityExtra.NonpositiveProduct
