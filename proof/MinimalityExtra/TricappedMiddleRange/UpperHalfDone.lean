module

public import MinimalityExtra.TricappedMiddleRange.UpperHalfPolynomial
public import MinimalityExtra.TricappedMiddleRange.UpperHalf

/-!
# The half `c ≤ vbar` of the middle range is settled

The polynomial inequality of `UpperHalfPolynomial.lean` gives `PolynomialLemma`, so the system has no solution there.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange

theorem polynomialLemma : PolynomialLemma := by
  intro Y p H c z v hY hY1 hp hH hc hz hv k V t hct h1t d E x U L A I D e Δ Rn q F f hB
  exact MinimalityExtra.TricappedMiddleRange.UpperHalfPolynomial.C_nonneg_of_B4_pos hY hY1 hp hH hc hz hv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl hct h1t hB

theorem no_solution_of_le {b c h t alpha M W R L : ℝ} (B : Box b c h t alpha M) (cv : c ≤ vbar b c h t alpha M) :
    ¬ Sys b c h t alpha M W R L := no_solution_upper_half polynomialLemma B cv

end MinimalityExtra.TricappedMiddleRange
