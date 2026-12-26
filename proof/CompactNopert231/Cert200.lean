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

theorem part_2_0_188 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe9d2e716ae638a4cea3b770e18bb90d149dd418aed576ccc46c4e6761a7b5ed5ce29399d518a9ccd726eda242e75cf38a5d09840593a078a5565c2278a5588bb829029d0716d13168a4e676f8c4714aac02baa5dd4202fad991cd149dd8ba911ed5aad44ce27742618164ab8491ce41943ce297646234963973c7d18a4eac4e08)
    (by decide +kernel)

theorem part_2_0_189 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf9a31466555321e68cd182ad570861a42ce0ac384d1349134498932cb6b34404b882ffe4c0dcb1ec4002b34a8f6cf6466941a56c260c1641cda1162b5627cd18a332ab530ef2f5afb702c5662ba709a26c6e90e11a71566c396c482b7a559c5066856fa9cf9b14c1b16059c528742610164d8a4c8063e86df58cd267634eba40eace72434e2b76380b3691546a678b4aedf5e11ed0f28bb8e5561f1dc459c555ea80393976462ca9c52cdcb34a7d6e3cfce6c99bd1376d6e2967172cd4cf456411060b28be1cb289caa9c95a5ec471164a462b96775c4534848b15aadc7a1162f5402b93189bb8f90c995cd3895d60b0a0b2884)
    (by decide +kernel)

theorem part_2_0_190 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x365d49c4b52ce2a950d6cdeacee40a99c4aef15f1f1decd48dacc0a59c52e88ee0a408453166590326060d17ad2494b564b31f0a3e745c76f040128bab004f139c01317ad2625a69f6128acaa96a999f327c10b15a5d4356cacf4cef8e68bd5933f4743a982456933b152f2a5460695501a2b419d70b2786d834ce2aba36341c569561d9c28accaaa68510f36bbb64065ca28751713b67f2d53e75b52b968cdc67d938cceee1456556313c85179552695f8334e0a81e1e4fa29967133a8af6ab76434a2ac705ce14569551b35d8f45c4cab88866d38a97654c46af849d7640f19a452357dae8dbb831abe4d44c46076328ed50751c838242ec4ebd21f583cb944ca2b7da6f9a3a694e48ad2bf079c5f90b433955f989f5e1e2b48dd444)
    (by decide +kernel)

theorem part_2_0_191 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 24576, 8192, 16384, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b0de84150d77532bcbad5f16fdd69e70e454a29186fee6c5b7adf6e450c2a92d0ecacdc19ad84e4e13fb074912fc826a48655b7ec94302ae8fefaca00e5796ad8e19a80ea8d04c761e596dcff1a8bbde30f7be50e76ea854a2904acc1e2ad2264a557d5d5cd325aa5a0b1253e6aff0ae80c09a92e8725ed5edbcb3d4d0f2a672502529e2bc5fca6a9040eadc2f248fdac7a340efbd34aa9452305a5e95e6cb6fc3dcf394d47252412a6d619c34c86ab899)
    (by decide +kernel)

end CompactNopert231

end
