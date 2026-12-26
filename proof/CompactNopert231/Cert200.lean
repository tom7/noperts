module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 200 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_187 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe9d2e716ae638a4cea3b770e18bb90d149dd418aed576ccc46c4e6761a7b5ed5ce29399d518a9ccd726eda242e75cf38a5d09840593a078a5565c2278a5588bb829029d0716d13168a4e6762e46293aac02baa5dd4202fad991cd149dd8ba911ed5aad44ce27742618164ab8491ce41943ce297646234963973c7d18a4eac4e08)
    (by decide +kernel)

theorem part_2_0_188 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7cd18a332aa990f34668c156ab8430d21670561c2689a489a24c49965b59a2025c417ff2606e58f6200159a547b67b2334a0d2b613060b22fd12c4eac4f9a31466556a61de5eb5f6e058acc574e1344d8dd21c234e2acd872d89056f4ab38a0cd0adf539f36298362c0b38a50e84c202c9b149900c7d0dbeb19a4cec697b09265dd4d38a406da380b3691546a678b4aedf5e11ed0f28bb8e5566c3965139555ea80393976462ca9c52cdcb34a7d6e3cfce6c99bd1376d6e2967172cd4cf456405060b28be1cb289caa9c95a5ec471164a462b96775c4d9d24a272aadc7a1162f5402b93189bb8f90c995cd3895d6050a0b2884)
    (by decide +kernel)

theorem part_2_0_189 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x6cba93896a59c552a1ad9bd59dc81533895de2be3e3bd9a91b59814b38a5d11dc148108a62ccb2064c0c1a2f5a49296ac9663e147ce8b8ede080251756009e27380262f5a4c4b4d3ec251595516f466760bed6d571515d4356cacf4cef8e68bd5933f4743a982456933b152f2a5460695501a2b419d70b2786d834ce2aba36341c569561d9c28accaaa68510f36bbb64065ca28751713b67f2d53e75b52b968cdc67d938c64799167156313c85179552695f8334e0a81e1e4fa29967133a8af6ab76434a2ac705ce14569551b35d8f45c4cab88866d38a97654c46af849d7640f19a452357dae8dbb831abe4d44c46076117ed503c66818a46ec4ebd21f583cb944ca2b7da6f9a3a694e48ad2bf079c5f90b433955f989f5e1e2b48dd444)
    (by decide +kernel)

theorem part_2_0_190 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b0de84150d77532bcbad5f16fdd69e70e454a29186fee6c5b7adf6e450c2a92d0ecacdc19ad84e4e13fb074912fc826a48655b7ec94302ae8fefaca00e5796ad8e19a80ea8d04c761e596dcff1a8bbde30f7be50e76ea854a2904acc1e2ad2264a557d5d5cd325aa5a0b1253e6aff0ae80c09a92e8725ed5edbcb3d4d0f2a672502529e2bc5fca6a9040eadc2f248fdac7a340efbd34aa9452305a5e95e6cb6fc3dcf394d47252412a6d619c34c86ab899)
    (by decide +kernel)

end CompactNopert231

end
