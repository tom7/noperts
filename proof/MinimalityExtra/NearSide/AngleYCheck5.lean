module

public import MinimalityExtra.NearSide.AngleYCovers

/-! # One wrong sign on the near side: the test of a cover -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem check5 : check F15 (V .tau * F15) N1 T5 = true := by decide +kernel

end MinimalityExtra.NearSideY
