module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial

/-!
# The third case: definitions
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

/-- The linear consequence of `(d)`, as a function of `y = Y`. -/
noncomputable def rD (A V i β H c Z w y : ℝ) : ℝ :=
    (1 + H + c * β + (1 - c) * w) * H * ((1 + H + c * β - c * w) * A + i * w + c * i * Z)
    - ((1 + H + c * β + (1 - c) * w) * ((c * i - w) * i + (1 - c) * H * H)
      - (H * i + (c * i - w) * (1 + β)) * (1 - c) * H) * y
    - (H * i + (c * i - w) * (1 + β)) * ((1 - c) * Z + c * i * V)

end MinimalityExtra.TricappedMiddleRange.CaseThree
