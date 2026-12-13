module

public import Minimality.Type29CapSandwich

@[expose] public section

open Finset

namespace Minimality.H29

/-- Orientations on an affine segment of view vectors. -/
noncomputable def capArcView (u v : ℝ³) (t : ℝ) : ℝ³ := (1-t) • u+t • v

theorem capArcView_det (a b u v : ℝ³) (t : ℝ) :
    Split.det3 a b (capArcView u v t) =
      Split.det3 a b u+t*(Split.det3 a b v-Split.det3 a b u) := by
  simp only [Split.det3,capArcView,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def capArcTriples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  univ.filter fun ijk => ijk.1 < ijk.2.1 ∧ ijk.2.1 < ijk.2.2

private theorem capArcTriples_card : capArcTriples.card = 20 := by decide

noncomputable def capArcOrient (x : Fin 6 → ℝ³) (u : ℝ³)
    (ijk : Fin 6 × Fin 6 × Fin 6) : ℝ :=
  Split.det3 (x ijk.2.1-x ijk.1) (x ijk.2.2-x ijk.1) u

/-- Cut the view segment at its nonconstant projected triple ties. -/
noncomputable def capArcCuts (x : Fin 6 → ℝ³) (u v : ℝ³) : Finset ℝ := by
  classical
  exact (capArcTriples.filter fun ijk => capArcOrient x u ijk ≠ capArcOrient x v ijk).image
    fun ijk => capArcOrient x u ijk/(capArcOrient x u ijk-capArcOrient x v ijk)

theorem capArcCuts_card_le (x : Fin 6 → ℝ³) (u v : ℝ³) :
    (capArcCuts x u v).card ≤ 20 := by
  classical
  unfold capArcCuts
  exact card_image_le.trans ((card_filter_le _ _).trans_eq capArcTriples_card)

/-- Every nonconstant triple tie is recorded by the finite partition. -/
theorem capArc_mem_cuts_of_tie (x : Fin 6 → ℝ³) (u v : ℝ³)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k) {t : ℝ}
    (hne : capArcOrient x u (i,j,k) ≠ capArcOrient x v (i,j,k))
    (hz : capArcOrient x (capArcView u v t) (i,j,k) = 0) :
    t ∈ capArcCuts x u v := by
  classical
  let A := capArcOrient x u (i,j,k)
  let B := capArcOrient x v (i,j,k)
  have hz' : A+t*(B-A) = 0 := by
    simpa only [A,B,capArcOrient,capArcView_det] using hz
  unfold capArcCuts
  exact mem_image.2 ⟨(i,j,k),mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,hij,hjk⟩,hne⟩,
    ((eq_div_iff (sub_ne_zero.mpr hne)).2 (by linarith only [hz'])).symm⟩

/-- Within any root-free interval, every projected triple has a constant
orientation sign. A triple that is collinear throughout needs no cut. -/
theorem capArcOrient_signStable (x : Fin 6 → ℝ³) (u v : ℝ³)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    {s t : ℝ} (hst : s ≤ t) (hcut : ∀ z ∈ capArcCuts x u v, z < s ∨ t < z) :
    let a := x j-x i
    let b := x k-x i
    (0 < Split.det3 a b (capArcView u v s) ↔ 0 < Split.det3 a b (capArcView u v t)) ∧
      (Split.det3 a b (capArcView u v s) < 0 ↔ Split.det3 a b (capArcView u v t) < 0) := by
  classical
  intro a b
  rw [capArcView_det,capArcView_det]
  let A := Split.det3 a b u
  let B := Split.det3 a b v
  change (0 < A+s*(B-A) ↔ 0 < A+t*(B-A)) ∧ (A+s*(B-A) < 0 ↔ A+t*(B-A) < 0)
  by_cases he : A = B
  · simp [he]
  let z := A/(A-B)
  have hz : z ∈ capArcCuts x u v := by
    unfold capArcCuts
    apply mem_image.2
    refine ⟨(i,j,k), mem_filter.2 ⟨?_,he⟩,rfl⟩
    exact mem_filter.2 ⟨mem_univ _,hij,hjk⟩
  have hroot : z*(A-B) = A := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  have fact (r : ℝ) : A+r*(B-A) = (r-z)*(B-A) := by linear_combination -hroot
  rw [fact s,fact t]
  rcases hcut z hz with hleft | hright
  · have hs := sub_pos.mpr hleft
    have ht := sub_pos.mpr (hleft.trans_le hst)
    simp only [mul_pos_iff, mul_neg_iff, hs, ht, true_and, hs.not_gt, ht.not_gt,
      false_and, or_false]
  · have hs := sub_neg.mpr (hst.trans_lt hright)
    have ht := sub_neg.mpr hright
    simp only [mul_pos_iff, mul_neg_iff, hs, ht, true_and, hs.not_gt, ht.not_gt,
      false_and, false_or]

/-- A free view on either closed boundary arc is a cap certificate. -/
theorem capSandwichClosedFree29_of_arc {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    (hfree : Split.FreeAt ((univ.erase 6).image x) (capArcView (x 3-f) (x j-f) t)) :
    CapSandwichClosedFree29 x := by
  rcases hj with rfl | rfl
  · refine ⟨f,hf,![1-t,t,0],?_,?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr ht.2
      · exact ht.1
      · exact le_rfl
    · simpa [capArcView,cap29Ray] using hfree
  · refine ⟨f,hf,![1-t,0,t],?_,?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr ht.2
      · exact le_rfl
      · exact ht.1
    · simpa [capArcView,cap29Ray] using hfree

/-- No free view on either closed boundary arc survives the canonical residue. -/
theorem CapSandwichHole29.no_arc_free {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin 7) (hj : j = 4 ∨ j = 5) :
    ¬ Split.FreeAt ((univ.erase 6).image x) (capArcView (x 3-f) (x j-f) t) :=
  fun hfree => h.2 (capSandwichClosedFree29_of_arc hf ht j hj hfree)

end Minimality.H29
