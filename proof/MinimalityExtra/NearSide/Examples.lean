module

public import MinimalityExtra.NearSide.AngleY

/-! # The hypotheses can hold together -/

@[expose] public section

namespace MinimalityExtra.NearSideY

theorem nums_example : Nums (1 / 2) (1 / 2) 1 (1 / 8) 0 (1 / 5) 4 1 4 (1 / 2) (1 / 4) (1 / 5) (1 / 4) := by
  constructor <;> norm_num

example := first_nonneg nums_example (D := 1) (a := 0) (b := 0) (d := 0) (v := 1 / 2) (t := 33 / 8) (by norm_num) (by norm_num) rfl rfl rfl rfl
  (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra.NearSideY
