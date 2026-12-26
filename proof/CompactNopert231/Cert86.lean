module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 86 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_396 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23232, 23296, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x126e1f46d7855d60ed0a2356bc2aed81e9a2f00c17b55848e66b268739b190bdaae64070b6318a385ed57af26629571b9725cba4247923c617631c158da812b0963e219dcdf1835a0da4af9a7aede4185d34c60064ea3baa12188f185d6146382b1b502560d7417b2ce7645dc74f93c35e20bac25ce3b1737cb970ac9677906176019270f06a60bc8a97b7ad4d413f0b205aaed72b7c4dbb1e4185d27fd5674d7601a0692fb9f25e4185d28763a4ed5bb8ab299e4185d8b235866f91976350bc8375c0324e1e0d4c179152c5de19f1aa600d11a65eb9e54f20c2ea5cc58e5e729072a693779061758e7146647d27760738f70bc83764e9e96c0dadf35bbc5385e41bad0)
    (by decide +kernel)

theorem part_0_0_397 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 23040, 23296, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x40cba9ec888cf2055)
    (by decide +kernel)

theorem part_0_0_398 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23296, 23552, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3f1a15ec888c478557e342c4d7dd82f22b00a8f87937305e454efe6dc86faea66db46381870d352da51973c830ba976390d1dc67542433c830bafae478a24b28e47351e47037902e8327e7e6c447c6836ce6dab2298bb7906177882d1d4b664d71c645c2f20dd653db43ac5a35bd3d9e4185d0770f74973bb7542430de40bb16ac96c25fe4260c57446e02f20dd700a8f87937305e454f7b16da41a2dc6f5765d0f20c2ef1b44295aebcbcc944b91e30ba11d5d65d91da65579061762792e2915b596e592cf20c2eb100c9387835305e45507e966f29bdab37d70755a54d3c830ba88cfb7930d46fb82af2b879061746009c432c4d3cef3c12bc57237902ef617c5286038b952c938de40ba0a7e2bb32bac6ba50483bc830bb1760aab2d69cd2bb7c9b85e41bae019270f06a60bc8aa1ecf4da5093316dcdd2bf4bca79061757aa22f4b1317c6a37902eb04e9cb76af1c90b71546510f20c2ea7b1ef2653aa32e8a0c821e4185d3f80335ae24b8ad2d88f185d112bdc95549835930a875bb092f20c2eb)
    (by decide +kernel)

theorem part_0_0_399 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23296, 23552, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3f79f94f353fbe9c1b00488589b1a1a0582aa02e3da41865)
    (by decide +kernel)

theorem part_0_0_400 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 23296, 23552, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x42ee02d88d4095e273a380ad7571350ae39258b9d646358b0eb272c71a1bc81774d2d21bc8aa22011e6e2076a45de7e74eb9cc7206f205d7a69690de45527dc60f259cbaf89ee9a7ac79a79061748)
    (by decide +kernel)

end CompactNopert231

end
