module

public import Compact.ViewCharts

@[expose] public section

/-!
# The theorems about a solid, and an overview of the library

To prove something about a solid with integer vertices, define it as a `Solid`, choose the regions near the identity that are left to other proofs, and let the search program
(`search/compact`) find a certificate for each root box. A theorem `check … = true := by decide +kernel` checks a certificate, and `check_sound` turns it into `Covered`. A large
certificate can be cut into parts for smaller boxes, with a theorem for each part, and `Covered.split` joins them.

* `isNopert_of_covered`: a solid with all permutations of the coordinates as symmetries is a nopert, if its four root boxes are covered and if the identity is the only fit in
  the regions. For a solid with all symmetries of the tetrahedron (`isNopert_of_covered_td`) there is one root box. Both are cases of one theorem about a `Symmetry`.
* `exists_handled` is the statement for fits with contact.
* `exists_region`: for a solid without symmetries there are twelve root boxes, four for each view chart, and the regions are small sets of rotations. If they are covered, a
  shadow fits into a shadow, also with contact, only if the relative rotation is in one of these sets.

## The files

They are in an order for reading. Each group needs only the groups before it, and the theorem of this file needs only the statement and the reduction, not the checkers.

**The statement.** `Solid`: integer vertices. `Defs`: poses, passages and fits. `Shadow`: from shadows in space to these. `Symmetry`: the domain of the poses for a group of
symmetries. `Region`: boxes, and the claim `Covered` that a certificate proves.

**The reduction of all poses to the domain.** `Quaternion`: the four charts for a rotation. `Group`: groups of symmetries. `Reduction`: the general theorem, for one view chart.
`Shift` and `ViewCharts`: three view charts. `Main`: this file. For other groups there are `Cube`, and with the golden ratio (`Golden`) and quaternions for the group (`Turns`)
`Icosahedral`, `IcosahedralFull` and `Fivefold`.

**The checker for the poses away from the identity.** `Check` has only definitions, and `Sound` proves that it is correct. The steps are: `Digits` and `Lanes`, numbers as lists of
digits; `Arith`, `Forms` and `Contacts`, the arithmetic of the checker; `LeafTest`, what a successful test of a leaf says, in integers; `Gap`, `Corners` and `Multipliers`, why
finitely many inequalities are enough for a box; `LeafGap`, a leaf is correct.

**Polynomials on a box.** `PolyEval` has only definitions: how one large integer tests all Bernstein coefficients. `PolyDigits`, `PolyRep` and `PolyBox` prove that this is correct.
These files and `Digits` don't depend on the others.

**Local charts, for the poses near the identity.** `LocalCheck` and `LocalPack` have the checker, and `LocalSpec` the charts at a view and along a curve of views. `LocalValue`,
`LocalLeaf`, `LocalTree` and `LocalCover` prove that it is correct. `SpecialCharts`, `SpecialViews` and `TetraViews` have the regions that solids with certain symmetries need.

**Charts with coefficients in a number field**, where the exact vertices matter. `FieldCheck` has the checker; `FieldRep`, `FieldValue`, `FieldLeaf` and `FieldTree` prove that it is
correct. `FieldForm` helps to use such charts, and `FieldHull` is for solids that depend on a parameter.

**Consequences.** `Similar`: solids in another frame or scale. `Unique`: a solid fits into itself only by its symmetries. `Robust`: the form for robust noperts.
-/

namespace Compact

open scoped Matrix

/-! ### With symmetries -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {S : Symmetry} {G : Set (Matrix (Fin 3) (Fin 3) ℝ)}

theorem inBox_symmetry_root (hS : S.Reduces G) {p q x y z : ℝ} (hd : S.View p q) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    InBox S.root p q x y z := by
  obtain ⟨hp, hq, hp', hq', -, -⟩ := hd
  have hx := abs_le.mp hx; have hy := abs_le.mp hy; have hz := abs_le.mp hz
  have h : (((S.low + 1).toNat : ℕ) : ℝ) = S.low + 1 := by
    have := Int.toNat_of_nonneg (show 0 ≤ S.low + 1 by linarith [hS.low])
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  unfold Symmetry.root
  constructor <;> push_cast [h] <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩

/-- **Fits of a solid with symmetries.** Each fit, also with contact, is equivalent to the identity or to a pose in one of the regions. If it is strict, the other pose is strict too. -/
theorem exists_handled (hS : S.Reduces G) (hV : Acts G V) {T : List Region} (H : ∀ c < S.charts, Covered V S T c S.root) {r : ℝ → ℝ → Prop} (hr : Homogeneous r)
    (hle : ∀ {a b}, r a b → a ≤ b) {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r V n R) :
    ∃ g ∈ G, ∃ k ∈ G, ∃ (p q q₀ : ℝ) (u : Fin 3 → ℝ), (∃ l : ℝ, l • (g *ᵥ n) = ![1, p, q]) ∧ S.View p q ∧ Cell S.rad S.walls ![1, p, q] q₀ u ∧
      Inside r V ![1, p, q] q₀ u ∧ Handled T p q q₀ u ∧ 0 < qsq q₀ u ∧ qsq q₀ u • act ![1, p, q] (g * R * gᵀ) k = turnMat q₀ u := by
  obtain ⟨g, hg, k, hk, p, q, hl, hd, c, hc, x, y, z, hx, hy, hz, hcell, hf, hpos, hQ⟩ := exists_pose hS hV hr hn hR h
  exact ⟨g, hg, k, hk, p, q, _, _, hl, hd, hcell, hf, H c hc p q x y z (inBox_symmetry_root hS hd hx hy hz) ⟨hd, hcell⟩ (hf.fits hle), hpos, hQ⟩

/-- A solid isn't Rupert if no pose in the regions is a passage. This is weaker than `RegionOK`: other fits with contact are allowed. -/
theorem not_isRupert_of_noPassage [Fintype J] [Nonempty J] (hS : S.Reduces G) (hV : Acts G V) {T : List Region}
    (hT : ∀ R ∈ T, ∀ (p q : ℝ) (w : Fin 3 → ℝ), S.View p q → Cell S.rad S.walls ![1, p, q] 1 w → InRegion R p q w → ¬ Passage V ![1, p, q] 1 w)
    (H : ∀ c < S.charts, Covered V S T c S.root) : ¬ IsRupert (verts V) := fun h => by
  obtain ⟨n, hn, R, hR, h⟩ := exists_insideM_of_isRupert h
  obtain ⟨g, -, k, -, p, q, q₀, u, -, hd, hcell, hpass, hu | ⟨h1, A, hA, hin⟩, -⟩ := exists_handled hS hV H homogeneous_lt le_of_lt hn hR h
  · rw [hu] at hpass; exact not_passage_identity _ _ hpass
  · rw [h1] at hcell hpass; exact hT A hA p q _ hd hcell hin hpass

theorem not_isRupert_of_covered [Fintype J] [Nonempty J] (hS : S.Reduces G) (hV : Acts G V) {T : List Region} (hT : ∀ R ∈ T, RegionOK V R S)
    (H : ∀ c < S.charts, Covered V S T c S.root) : ¬ IsRupert (verts V) :=
  not_isRupert_of_noPassage hS hV (fun R hR p q w hd hc hin => (hT R hR p q w hd hc hin).not_passage) H

end

/-- **A solid with all permutations of the coordinates as symmetries is a nopert**, if its four root boxes are covered. -/
theorem isNopert_of_covered (P : Solid) (hP : P.Symmetric) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R) (H : ∀ c < 4, Covered P.vert .s3 T c root) :
    IsNopert P.verts :=
  ⟨P.not_coplanar, not_isRupert_of_covered s3_reduces hP.acts hT H⟩

/-- **A solid with the symmetries of the tetrahedron is a nopert**, if its root box is covered. -/
theorem isNopert_of_covered_td (P : Solid) (hP : P.HasSymmetry Symmetry.tetra) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R .td) (h : Covered P.vert .td T 0 Symmetry.td.root) :
    IsNopert P.verts :=
  ⟨P.not_coplanar, not_isRupert_of_covered td_reduces hP.acts hT fun c hc => by obtain rfl := Nat.lt_one_iff.mp hc; exact h⟩

/-! ### With three view charts -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ}

/-- The same for a group with three view charts. -/
theorem not_isRupert_of_covered_charts [Fintype J] [Nonempty J] {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {S : ℕ → Symmetry} (hS : Symmetry.ReducesCharts S G) (hV : Acts G V)
    {T : ℕ → List Region} (hT : ∀ i : Fin 3, ∀ R ∈ T i, RegionOK (fun j => V j ∘ shift i) R (S i))
    (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) (S i) (T i) c root) : ¬ IsRupert (verts V) := fun h => by
  obtain ⟨n, hn, R, hR, h⟩ := exists_insideM_of_isRupert h
  obtain ⟨g, -, k, -, i, p, q, hd, c, hc, x, y, z, hx, hy, hz, hcell, hpass, -, -⟩ := exists_pose_charts hS hV homogeneous_lt hn hR h
  obtain ⟨hp, hq⟩ := hS.low i p q hd
  rcases H i c hc p q x y z (inBox_root hp hq hx hy hz) ⟨hd, hcell⟩ (hpass.fits le_of_lt) with h0 | ⟨h1, A, hA, hin⟩
  · rw [h0] at hpass; exact not_passage_identity _ _ hpass
  · rw [h1] at hcell hpass; exact (hT i A hA p q _ hd hcell hin).not_passage hpass

/-- **Fits of a solid without symmetries.** For each fit, also with contact, the relative rotation is the identity or in a region of a view chart. There the coordinates are shifted. -/
theorem exists_region {T : ℕ → List Region} (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) .none (T i) c root) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) V n R) :
    ∃ (i : Fin 3) (w : Fin 3 → ℝ), (w = 0 ∨ ∃ A ∈ T i, ∃ p q, InRegion A p q w) ∧ qsq 1 w • R = turnMat 1 (w ∘ (shift i).symm) := by
  obtain ⟨_, rfl, _, rfl, i, p, q, hd, c, hc, x, y, z, hx, hy, hz, hcell, hf, hpos, hQ⟩ := exists_pose_charts none_reduces (acts_one V) homogeneous_le hn hR h
  obtain ⟨hp, hq⟩ := none_reduces.low i p q hd
  have e : act (1 *ᵥ n) (1 * R * 1ᵀ) 1 = R := by simp [act, lfac]
  rw [e] at hQ
  -- the same in the view chart
  obtain ⟨w, hw, hQ⟩ : ∃ w : Fin 3 → ℝ, (w = 0 ∨ ∃ A ∈ T i, ∃ p q, InRegion A p q w) ∧ qsq 1 w • R.submatrix (shift i) (shift i) = turnMat 1 w := by
    rcases H i c hc p q x y z (inBox_root hp hq hx hy hz) ⟨hd, hcell⟩ hf with h0 | ⟨h1, A, hA, hin⟩
    · rw [h0] at hQ hpos
      generalize tq c 1 x y z = t at hQ hpos
      have ht : t ^ 2 ≠ 0 := by simpa [qsq] using hpos.ne'
      refine ⟨0, Or.inl rfl, ?_⟩
      have e : turnMat t 0 = t ^ 2 • turnMat 1 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [turnMat]
      refine smul_right_injective _ ht ?_
      simp only [← e, ← hQ, smul_smul]
      simp [qsq]
    · rw [h1] at hQ
      exact ⟨uv c 1 x y z, Or.inr ⟨A, hA, p, q, hin⟩, hQ⟩
  -- back to the coordinates of the solid
  refine ⟨i, w, hw, ?_⟩
  have ew : w = (w ∘ (shift i).symm) ∘ shift i := by funext j; simp
  rw [ew, turnMat_shift, ← ew] at hQ
  ext a b
  simpa using congrFun (congrFun hQ ((shift i).symm a)) ((shift i).symm b)

end

end Compact

end
