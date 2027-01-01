module

public import MinimalityExtra.NearSide.AngleYCovers

/-! # One wrong sign on the near side: the test of a cover -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem check2 : check F12 (V .tau * F12) N1 T2 = true := by decide +kernel

end MinimalityExtra.NearSideY
