module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 232 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 16384, 24576, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x98bc3c10d4f1294676942effce961b56155ba0b685577e10b56aa9802a448812e54060b56677a88d1942d54189ab57cae8d04c5e1e0be16b4104d3abcb7ca04c6e1ecc9d5736acab7a1f36b84e195ed57feda9647e575f58acc57b8b2b03b6b59ae2554175e571b2799e52c5ab7d8d8cc8ef562e670cccecef5b7b14fbe622e598b2decfeedd154922b305f7fa3194b5a4c87bc5239654565754f4ec0c56290082c2dafece735f0ab16643983b988b56a3143bb002f3680ed7a7738b4c576271ca7971eda6d3156f46cf07139c96f058d5694f482c5a67544bb5f924da70abb916b86d3056ecbe7004c5e1e015833ca050b4eafe5cb16ee7341d54a70254fa77984064b567106d85cad9c1e41b2d4315a5d307e2d686d7244c4e176409170ea520828a4eed6078a552e2dd5ab044c44aff368e2098dc3c5d7d905cb5ba2ebd9d19db896a34e60bad4f5bae97f56b556ac417426370f3d2bfcece58cbaad5882f737562a30ea3d5f6205ab33adb3b7a8699546a4417da8fb71f1e8da20aff260e54dedff9cdb1309f6d347293884)
    (by decide +kernel)

theorem part_2_2_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 16384, 24576, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1bdc3a9823461578bce93e18c434a7a34a30bcdf461ec27474a34e557ba2de8da70abbf6c0b96a061653d9a7105d9176beabdbd1b4e50bde4da9a1ec56755c72aab2b4945759ccc011b3f932e24ae3ab4735af2cb9a729036c4159081d640bdaa83d2fb185ab55bd7aca2c5815aac0f6beeb29e310657a29482b4aae3cb71b3950bbd5d4c05bdac07631e9bb5eb18836b57bbef906cb4ead5882ea5e06b2c60e928154f105d35d3838acc708142f509d06d1d80ef2cf59b930136eb1aed51c41953d0b5edaa8cd02d5a9d713c8b2417b5534ed3d09efd82d12a0c8544d6bbfd395db05ab13ee855a18f36d94b376375b2ecee3ca7735640da67b9c63637140b9a7749e3d39b7d3bbd1676f5451bcd4b7543b5cb38836c64e5fc3d855b42ab6c6dcc36ac4ac4e44)
    (by decide +kernel)

theorem part_2_2_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

end CompactNopert231

end
