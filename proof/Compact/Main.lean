module

public import Compact.Sound
public import Compact.Cyclic

@[expose] public section

/-!
# The theorems about a solid

To prove something about a solid with integer vertices, define it as a `Solid`, choose the regions near the identity that are left to other proofs, and let the search program
(`search/`) find a certificate for each root box. A theorem `check … = true := by decide +kernel` checks a certificate, and `check_sound` turns it into `Covered`. A large
certificate can be cut into parts for smaller boxes, with a theorem for each part, and `Covered.split` joins them.

* `isNopert_of_covered`: a solid with all permutations of the coordinates as symmetries is a nopert, if its four root boxes are covered and if the identity is the only fit in
  the regions. For a solid with all symmetries of the tetrahedron (`isNopert_of_covered_td`) there is one root box. Both are cases of one theorem about a `Symmetry`;
  `handled_of_fits` is the statement for fits with contact, and `Unique.lean` proves that each of them comes from a symmetry. The regions of `SpecialCharts.lean` and `TetraViews.lean` have local charts, with certificates of their own.
* `exists_region`: for a solid without symmetries there are twelve root boxes, four for each view chart, and the regions are small sets of rotations. If they are covered, a
  shadow fits into a shadow, also with contact, only if the relative rotation is in one of these sets. `Robust.lean` has the form for robust noperts.

`Shadow.lean` relates `P.verts` to other definitions of the vertices, and `Similar.lean` treats a solid in another frame or scale.
-/

namespace Compact

open scoped Matrix

theorem inBox_root {p q x y z : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : InBox root p q x y z := by
  have hp := abs_le.mp hp; have hq := abs_le.mp hq; have hx := abs_le.mp hx; have hy := abs_le.mp hy; have hz := abs_le.mp hz
  unfold root
  constructor <;> push_cast <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩

/-! ### With symmetries -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {S : Symmetry}

theorem inBox_symmetry_root (hS : S.Reduces) {p q x y z : ℝ} (hq : (S.low : ℝ) ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    InBox S.root p q x y z := by
  have hx := abs_le.mp hx; have hy := abs_le.mp hy; have hz := abs_le.mp hz
  have h : (((S.low + 1).toNat : ℕ) : ℝ) = S.low + 1 := by
    have := Int.toNat_of_nonneg (show 0 ≤ S.low + 1 by linarith [hS.low])
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  unfold Symmetry.root
  constructor <;> push_cast [h] <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩

/-- **Fits of a solid with symmetries.** Each fit, also with contact, is equivalent to the identity or to a pose in one of the regions. -/
theorem handled_of_fits (hS : S.Reduces) (hV : S.Acts V) {T : List Region} (H : ∀ c < S.charts, Covered V S T c S.root) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) V n R) :
    ∃ g ∈ S.mats, ∃ k ∈ S.mats, ∃ (p q q₀ : ℝ) (u : Fin 3 → ℝ), (S.low : ℝ) ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ Cell S.walls ![1, p, q] q₀ u ∧ Handled T p q q₀ u ∧
      qsq q₀ u • act ![1, p, q] (real g * R * (real g)ᵀ) k = turnMat q₀ u := by
  obtain ⟨g, hg, k, hk, p, q, -, hq, hqp, hp, c, hc, x, y, z, hx, hy, hz, hcell, hf, -, hQ⟩ := exists_pose hS hV homogeneous_le hn hR h
  exact ⟨g, hg, k, hk, p, q, _, _, hq, hqp, hp, hcell, H c hc p q x y z (inBox_symmetry_root hS hq hqp hp hx hy hz) ⟨fun _ => hqp, hcell⟩ hf, hQ⟩

theorem not_isRupert_of_covered [Fintype J] [Nonempty J] (hS : S.Reduces) (hV : S.Acts V) {T : List Region} (hT : ∀ R ∈ T, RegionOK V R S)
    (H : ∀ c < S.charts, Covered V S T c S.root) : ¬ IsRupert (verts V) := by
  rintro ⟨I, hI, o, O, hO, h⟩
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  obtain ⟨g, -, k, -, p, q, -, hq, hqp, hp, c, hc, x, y, z, hx, hy, hz, hcell, hpass, -, -⟩ :=
    exists_pose hS hV homogeneous_lt (view_ne_zero hO) (relative_mem hI hO) (insideM_of_rupert h2 h)
  rcases H c hc p q x y z (inBox_symmetry_root hS hq hqp hp hx hy hz) ⟨fun _ => hqp, hcell⟩ (Passage.fits hpass) with h0 | ⟨h1, R, hR, hin⟩
  · rw [h0] at hpass; exact not_passage_identity _ _ hpass
  · rw [h1] at hcell hpass; exact (hT R hR p q _ hq hqp hp hcell hin).not_passage hpass

end

/-- **A solid with all permutations of the coordinates as symmetries is a nopert**, if its four root boxes are covered. -/
theorem isNopert_of_covered (P : Solid) (hP : P.Symmetric) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R) (H : ∀ c < 4, Covered P.vert .s3 T c root) :
    IsNopert P.verts :=
  ⟨P.not_coplanar, not_isRupert_of_covered s3_reduces hP.acts hT H⟩

/-- The same, with the certificates of the four root boxes. -/
theorem isNopert_of_checks {P : Solid} (hP : P.Symmetric) {T : List Region} (hT : T.Forall (RegionOK P.vert)) {fuel D0 D1 D2 D3 : ℕ}
    (h0 : check P .s3 T 0 root fuel D0 = true) (h1 : check P .s3 T 1 root fuel D1 = true) (h2 : check P .s3 T 2 root fuel D2 = true)
    (h3 : check P .s3 T 3 root fuel D3 = true) : IsNopert P.verts :=
  isNopert_of_covered P hP (List.forall_iff_forall_mem.mp hT) fun c hc => by
    interval_cases c
    exacts [check_sound h0, check_sound h1, check_sound h2, check_sound h3]

/-- **A solid with the symmetries of the tetrahedron is a nopert**, if its root box is covered. -/
theorem isNopert_of_covered_td (P : Solid) (hP : P.HasSymmetry .td) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R .td) (h : Covered P.vert .td T 0 Symmetry.td.root) :
    IsNopert P.verts :=
  ⟨P.not_coplanar, not_isRupert_of_covered td_reduces hP.acts hT fun c hc => by obtain rfl := Nat.lt_one_iff.mp hc; exact h⟩

/-! ### Without symmetries -/

/-- **Fits of a solid without symmetries.** For each fit, also with contact, the relative rotation is the identity or in a region of a view chart. There the coordinates are shifted. -/
theorem exists_region {P : Solid} {T : ℕ → List Region} (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert .none (T i) c root) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) P.vert n R) :
    ∃ (i : Fin 3) (w : Fin 3 → ℝ), (w = 0 ∨ ∃ A ∈ T i, ∃ p q, InRegion A p q w) ∧ qsq 1 w • R = turnMat 1 (w ∘ (shift i).symm) := by
  obtain ⟨i, p, q, hp, hq, c, hc, x, y, z, hx, hy, hz, hpos, hf, hQ⟩ := exists_pose_chart homogeneous_le hn hR h
  -- the same in the view chart
  obtain ⟨w, hw, hQ⟩ : ∃ w : Fin 3 → ℝ, (w = 0 ∨ ∃ A ∈ T i, ∃ p q, InRegion A p q w) ∧ qsq 1 w • R.submatrix (shift i) (shift i) = turnMat 1 w := by
    rcases H i i.2 c hc p q x y z (inBox_root hp hq hx hy hz) ⟨fun h => absurd h (by decide), fun _ h => absurd h List.not_mem_nil⟩ hf with h0 | ⟨h1, A, hA, hin⟩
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

/-- If the region is a cube in each view chart, the relative rotation has a quaternion `(1, w)` with `|w i| ≤ 1 / k`. -/
theorem exists_small_rotation {P : Solid} {k : ℕ} (hk : 0 < k) (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert .none [cube k] c root) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) P.vert n R) :
    ∃ w : Fin 3 → ℝ, (∀ i, |w i| ≤ 1 / k) ∧ qsq 1 w • R = turnMat 1 w := by
  obtain ⟨i, w, hw, hQ⟩ := exists_region (T := fun _ => [cube k]) H hn hR h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have b : ∀ j, |w j| ≤ 1 / k := by
    rcases hw with rfl | ⟨A, hA, p, q, -, hrot⟩
    · intro j; simp
    · rw [List.mem_singleton.mp hA] at hrot
      simp only [cube, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hrot
      obtain ⟨r0, r1, r2⟩ := hrot
      have e : ∀ a : ℝ, |(k : ℝ) * a| ≤ 1 → |a| ≤ 1 / k := fun a h => by
        rw [abs_mul, abs_of_pos hk'] at h; rwa [le_div_iff₀ hk', mul_comm]
      intro j
      fin_cases j
      exacts [e _ (by simpa using r0), e _ (by simpa using r1), e _ (by simpa using r2)]
  refine ⟨w ∘ (shift i).symm, fun j => b _, ?_⟩
  have ew : w = (w ∘ (shift i).symm) ∘ shift i := by funext j; simp
  rw [← hQ, ← qsq_shift 1 (w ∘ (shift i).symm) i, ← ew]

end Compact

end
