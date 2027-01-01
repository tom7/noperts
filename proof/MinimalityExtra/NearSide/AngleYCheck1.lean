module

public import MinimalityExtra.NearSide.AngleYCovers

/-! # One wrong sign on the near side: the test of a cover -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem check1 : check F11 (V .tau * F11) N1 T1 = true := by decide +kernel

end MinimalityExtra.NearSideY
