module

public import MinimalityExtra.NearSide.AngleYCovers

/-! # One wrong sign on the near side: the test of a cover -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem check4 : check F14 F14 (V .tau) T4 = true := by decide +kernel

end MinimalityExtra.NearSideY
