module

public import Minimality.HFrame
public import Minimality.Slide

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

theorem sgn_cases (t : ℝ) : (if 0 < t then (1 : ℝ) else -1) = 1 ∨ (if 0 < t then (1 : ℝ) else -1) = -1 := by
  split_ifs <;> simp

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
