module

public import Minimality.HFrame
public import Minimality.Slide
public import Minimality.UniformTilt

@[expose] public section

namespace Minimality
open scoped RealInnerProductSpace Topology
open Filter

theorem sgn_pos (t d : ℝ) (h : 0 < t * d) : 0 < (if 0 < t then (1 : ℝ) else -1) * d := by
  split_ifs with ht
  · rw [one_mul]; nlinarith
  · have : t < 0 := by
      rcases lt_or_gt_of_ne (show t ≠ 0 from fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h)
        with h1 | h1
      · exact h1
      · exact absurd h1 ht
    nlinarith

theorem sgn_sq (t : ℝ) : (if 0 < t then (1 : ℝ) else -1) * (if 0 < t then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num

theorem sgn_cases (t : ℝ) : (if 0 < t then (1 : ℝ) else -1) = 1 ∨ (if 0 < t then (1 : ℝ) else -1) = -1 := by
  split_ifs <;> simp

/-- A unimodal sequence stays unimodal under `z ↦ ε z + K` for `ε = ±1`. -/
theorem IsCyclicUnimodal.affine_sign {k : ℕ} [NeZero k] (hk : 2 ≤ k) {z : ZMod k → ℝ}
    (hz : IsCyclicUnimodal z) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (K : ℝ) :
    IsCyclicUnimodal (fun i => ε * z i + K) := by
  rcases hε with rfl | rfl
  · -- a shift
    have hinj : Function.Injective (fun i => 1 * z i + K) := by
      intro i j hij; exact hz.1 (by simpa using hij)
    refine ⟨hinj, ?_⟩
    have := hz.2
    convert this using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · have h1 := hz.neg' hk
    have hinj : Function.Injective (fun i => -1 * z i + K) := by
      intro i j hij; exact hz.1 (by simpa using hij)
    refine ⟨hinj, ?_⟩
    have := h1.2
    convert this using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

namespace HFrame
variable {v g u0 N : ℝ³} {fG : ℝ³ → ℝ} (Fr : HFrame v g u0 N fG)
include Fr

end HFrame

namespace HFrame
variable {v g u0 N : ℝ³} {fG : ℝ³ → ℝ} (Fr : HFrame v g u0 N fG)
include Fr

end HFrame

end Minimality
end
