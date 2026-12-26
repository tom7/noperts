module

public import Compact.Sound
public import Compact.Cyclic

@[expose] public section

/-!
# The theorems about a solid

To prove something about a solid with integer vertices, define it as a `Solid`, choose the regions near the identity that are left to other proofs, and let the search program
(`search/`) find a certificate for each root box. A theorem `check … = true := by decide +kernel` checks a certificate, and `check_sound` turns it into `Covered`. A large
certificate can be cut into parts for smaller boxes, with a theorem for each part, and `Covered.split` joins them.

* `isNopert_of_covered`: a solid with all permutations of the coordinates as symmetries is a nopert, if its four root boxes are covered and if no pose of the regions is a
  passage. `handled_of_fits` is the statement for fits with contact. The regions of `SpecialCharts.lean` have local charts, with certificates of their own.
* `exists_small_rotation`: for a solid without symmetries there are twelve root boxes, four for each view chart, and the region is a small cube of rotations. If they are
  covered, a shadow fits into a shadow, also with contact, only if the relative rotation is in this cube. `Robust.lean` has the form for robust noperts.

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
variable {J : Type*} {V : J → Fin 3 → ℝ}

/-- **Fits of a symmetric solid.** Each fit, also with contact, is equivalent to the identity or to a pose in one of the regions. -/
theorem handled_of_fits (hV : Symmetric V) {T : List Region} (H : ∀ c < 4, Covered V true T c root) {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) V n R) :
    ∃ (σ τ : Equiv.Perm (Fin 3)) (p q q₀ : ℝ) (u : Fin 3 → ℝ), -1 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ Cell ![1, p, q] q₀ u ∧ Handled T p q q₀ u ∧
      qsq q₀ u • act ![1, p, q] (R.submatrix σ σ) τ = turnMat q₀ u := by
  obtain ⟨σ, τ, p, q, hq, hqp, hp, c, hc, x, y, z, hx, hy, hz, hcell, hf, hQ⟩ := exists_pose hV homogeneous_le hn hR h
  have hb := inBox_root (abs_le.mpr ⟨hq.trans hqp, hp⟩) (abs_le.mpr ⟨hq, hqp.trans hp⟩) hx hy hz
  exact ⟨σ, τ, p, q, _, _, hq, hqp, hp, hcell, H c hc p q x y z hb (fun _ => ⟨hqp, hcell⟩) hf, hQ⟩

theorem not_isRupert_of_covered [Fintype J] [Nonempty J] (hV : Symmetric V) {T : List Region} (hT : ∀ R ∈ T, RegionOK V R) (H : ∀ c < 4, Covered V true T c root) :
    ¬ IsRupert (verts V) := by
  rintro ⟨I, hI, o, O, hO, h⟩
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  obtain ⟨σ, τ, p, q, hq, hqp, hp, c, hc, x, y, z, hx, hy, hz, hcell, hpass, -⟩ :=
    exists_pose hV homogeneous_lt (view_ne_zero hO) (relative_mem hI hO) (insideM_of_rupert h2 h)
  have hb := inBox_root (abs_le.mpr ⟨hq.trans hqp, hp⟩) (abs_le.mpr ⟨hq, hqp.trans hp⟩) hx hy hz
  rcases H c hc p q x y z hb (fun _ => ⟨hqp, hcell⟩) (Passage.fits hpass) with h0 | ⟨h1, R, hR, hin⟩
  · rw [h0] at hpass; exact good_identity _ _ hpass
  · rw [h1] at hcell hpass; exact hT R hR p q _ hq hqp hp hcell hin hpass

end

/-- **A symmetric solid is a nopert.** -/
theorem isNopert_of_covered (P : Solid) (hP : P.Symmetric) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R) (H : ∀ c < 4, Covered P.vert true T c root) :
    IsNopert P.verts :=
  ⟨P.not_coplanar, not_isRupert_of_covered hP.vert hT H⟩

/-- The same, with the certificates of the four root boxes. -/
theorem isNopert_of_checks {P : Solid} (hP : P.Symmetric) {T : List Region} (hT : T.Forall (RegionOK P.vert)) {fuel D0 D1 D2 D3 : ℕ}
    (h0 : check P true T 0 root fuel D0 = true) (h1 : check P true T 1 root fuel D1 = true) (h2 : check P true T 2 root fuel D2 = true)
    (h3 : check P true T 3 root fuel D3 = true) : IsNopert P.verts :=
  isNopert_of_covered P hP (List.forall_iff_forall_mem.mp hT) fun c hc => by
    interval_cases c
    exacts [check_sound h0, check_sound h1, check_sound h2, check_sound h3]

/-! ### Without symmetries -/

/-- **Fits of a solid without symmetries.** For each fit, also with contact, the relative rotation has a quaternion `(1, w)` with `|w i| ≤ 1 / k`. -/
theorem exists_small_rotation {P : Solid} {k : ℕ} (hk : 0 < k) (H : ∀ i < 3, ∀ c < 4, Covered (P.chart i).vert false [cube k] c root) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) P.vert n R) :
    ∃ w : Fin 3 → ℝ, (∀ i, |w i| ≤ 1 / k) ∧ qsq 1 w • R = turnMat 1 w := by
  obtain ⟨i, p, q, hp, hq, c, hc, x, y, z, hx, hy, hz, hpos, hf, hQ⟩ := exists_pose_chart homogeneous_le hn hR h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- the same in the view chart
  obtain ⟨w, hw, hQ⟩ : ∃ w : Fin 3 → ℝ, (∀ i, |w i| ≤ 1 / k) ∧ qsq 1 w • R.submatrix (shift i) (shift i) = turnMat 1 w := by
    rcases H i i.2 c hc p q x y z (inBox_root hp hq hx hy hz) (fun h => absurd h (by simp)) hf with h0 | ⟨h1, A, hA, -, hrot⟩
    · rw [h0] at hQ hpos
      generalize tq c 1 x y z = t at hQ hpos
      have ht : t ^ 2 ≠ 0 := by simpa [qsq] using hpos.ne'
      refine ⟨0, fun i => by simp, ?_⟩
      have e : turnMat t 0 = t ^ 2 • turnMat 1 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [turnMat]
      refine smul_right_injective _ ht ?_
      simp only [← e, ← hQ, smul_smul]
      simp [qsq]
    · rw [h1] at hQ
      rw [List.mem_singleton.mp hA] at hrot
      refine ⟨uv c 1 x y z, fun i => ?_, hQ⟩
      simp only [cube, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hrot
      obtain ⟨r0, r1, r2⟩ := hrot
      have e : ∀ a : ℝ, |(k : ℝ) * a| ≤ 1 → |a| ≤ 1 / k := fun a h => by
        rw [abs_mul, abs_of_pos hk'] at h; rwa [le_div_iff₀ hk', mul_comm]
      fin_cases i
      exacts [e _ (by simpa using r0), e _ (by simpa using r1), e _ (by simpa using r2)]
  -- back to the coordinates of the solid
  refine ⟨w ∘ (shift i).symm, fun j => hw _, ?_⟩
  have ew : w = (w ∘ (shift i).symm) ∘ shift i := by funext j; simp
  rw [ew, turnMat_shift, qsq_shift] at hQ
  ext a b
  simpa using congrFun (congrFun hQ ((shift i).symm a)) ((shift i).symm b)

end Compact

end
