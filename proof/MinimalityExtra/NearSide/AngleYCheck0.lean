module

public import MinimalityExtra.NearSide.AngleYCovers

/-! # One wrong sign on the near side: the test of a cover -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem check0 : NearSideY.checkZero T0 = true := by decide +kernel

end MinimalityExtra.NearSideY
