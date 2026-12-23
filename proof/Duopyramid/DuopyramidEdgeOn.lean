module

public import Duopyramid.DuopyramidNuclear

/-! The dual 1:2:1 bound from centered energy estimates. See EdgeOn.md. -/
@[expose] public section
namespace TriangularDuopyramid.EdgeOn

open Nuclear Sparse
open scoped Matrix

noncomputable def dot (a b : Scores) : ℝ := ∑ i, a i * b i

private theorem young (a b : Scores) (t : ℝ) :
    2*t*dot a b ≤ t^2*energy a + energy b := by
  unfold energy dot
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [sq_nonneg (t*a i - b i)]

private theorem unit {U : Columns} (hu : Probe U) (k : Fin 3) : energy (U k) = 6 := by
  simpa [energy,sq] using hu.2 k k

/-- The usual quadratic estimate or one of the two low-rank exceptions.
Here the energies still include the factor of six. -/
def Budget (x y z : Scores) : Prop :=
  energy x + 2*energy y + energy z ≤ 24 ∨
  (energy y ≤ 12 ∧ ∃ (a b : ℝ) (h : Scores), a^2+b^2 = 1 ∧
    x = a • h ∧ z = b • h ∧ energy h ≤ 16/3) ∨
  (x = 0 ∧ z = 0 ∧ energy y ≤ 16)

theorem dual {U : Columns} (hu : Probe U) {x y z : Scores} (h : Budget x y z) :
    dot (U 0) x + 2*dot (U 1) y + dot (U 2) z ≤ 24 := by
  rcases h with h|⟨hy,a,b,v,hab,rfl,rfl,hv⟩|⟨rfl,rfl,hy⟩
  · linarith only [h,unit hu 0,unit hu 1,unit hu 2,
      young (U 0) x 1,young (U 1) y 1,young (U 2) z 1]
  · let u : Scores := a • U 0 + b • U 2
    have norm : energy u = 6 := by
      have e : energy u = a^2*energy (U 0) + b^2*energy (U 2) +
          (2*a*b)*dot (U 0) (U 2) := by
        simp only [energy,u,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have orth : dot (U 0) (U 2) = 0 := by simpa [dot] using hu.2 0 2
      rw [e,unit hu,unit hu,orth]
      linarith only [hab]
    have decomp : dot u v = dot (U 0) (a • v) + dot (U 2) (b • v) := by
      simp only [dot,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith only [norm,hy,hv,unit hu 1,decomp,young u v 1,young (U 1) y (3/2)]
  · simp only [show ∀ a, dot a 0 = 0 by simp [dot]]
    linarith only [unit hu 1,hy,young (U 1) y 2]

noncomputable def center (a : Scores) := shift a ((∑ i, a i)/6)

theorem variance (a : Scores) :
    36 * (energy (center a) / 6) = 6 * energy a - (∑ i, a i)^2 := by
  unfold energy center shift
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem certificate {Y : Columns}
    (budget : ∀ w : Rows, (∀ i, 0 ≤ w i) → constraints Y w = (1,0) →
      (support w).card ≤ 9 → Function.Injective (restricted (constraints Y) (support w)) →
      Budget (center (applyRows (Y 0) w)) (center (applyRows (Y 1) w))
        (center (applyRows (Y 2) w))) :
    Certificate Y ![1,2,1] := by
  intro w hw he hc hi U hu
  have eq (k : Fin 3) (a : Scores) : dot (U k) (center a) = dot (U k) a := by
    have sum : ∑ i, U k i = 0 := by
      rw [Fin.sum_univ_six,(hu.1 k).1,zero_add,(hu.1 k).2]
    simp only [dot,center,shift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      sum,zero_mul,sub_zero]
  have le := dual hu (budget w hw he hc hi)
  rw [eq,eq,eq] at le
  norm_num [pairing,Fin.sum_univ_three]
  exact le

/-- Coefficientwise positivity of a homogeneous quartic, including
the endpoint that would be at infinity in affine coordinates. -/
theorem quartic {a b c d e s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ a*s^4 + b*s^3*t + c*s^2*t^2 + d*s*t^3 + e*t^4 := by positivity

end TriangularDuopyramid.EdgeOn
