module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 61 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_250 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22512, 22528, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3c6a72ee2db6c8cc573147246509e40bbe80b7c76d16cf5c6505ee5742ebf6bba651979c8e23027902ef48855376237394286b61db04d5591e20bbe580036a418e2932353bb13a688f105d2d89dae734fbeeb1a162109abc8166176bc820ba150f82ec15d8207985d3ea5979041762d73d915b495b2e4d23bc820bad0c442f37cb4001b5185b4eaa4da96eca74ac4f205d54cf62ba22766b2371615d3ca94b7904174f419a4178d56bae90d992ceb0ed0a6e95f65dd09e40bb05603d16053d846dc362e4b7419f585e413b9d01d0dac016e17b55e0828dc1332c67455b758e989427902e8d8a1d57194fb74a5846f4ada967b23c417429df35de3e33446307aa54f2f2082ec5bae35b0e3576e742b663c67a2bb79041774c3222b6c2da9ad3c7151e90bc82761fa801e4c2d5550ecdc3f405e413ad40364e1ded4c17915d8b1d5719687c069fb4fa74a584b0bc827562ec6d52e9b33d18fcd29897904177120cf9d39b7ac666196a9dcd856c2f209d27d62a95201b8796cdaa69047882eccaa5a1cfaba766bd1c7d34931447882eb5d70cde8cb6666b8d4f49d2f2082ece0f146705666c60a284b1739549b0bc827485c28009d282f237ad6dc537c91e20bac1cc23a78d669baec8cd56d74854fb0bc82767419a4178d5e70517ad97c828e461c348e42f209de74517b11770d236d6cc99248f105d31a)
    (by decide +kernel)

theorem part_0_0_251 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20032, 22496, 22528, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x105d83f1c4af2055bd400050b33c61451bb440b0d417904eb)
    (by decide +kernel)

theorem part_0_0_252 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22464, 22528, 16392, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3110bcd9002f9c908f0ab6820f4d79f35000cfffafff6f4d71e7b0f00f77f17390b6fe27b48195c)
    (by decide +kernel)

theorem part_0_0_253 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22464, 22528, 16384, 16400, 16368, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3bf181228c4113981d34e439fc459b1ed105d)
    (by decide +kernel)

theorem part_0_0_254 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22464, 22528, 16384, 16400, 16368, 16376, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1c6aaf2617895)
    (by decide +kernel)

theorem part_0_0_255 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20048, 22464, 22496, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2b29091e1c3c5250713dc6bc2afa02df1db45b3d719417b955ded2c753ee7f3021f842b82b4f6882ee781d11d08ecd7855e9330e845cbd695729b0bdca8666e2f289a95a7382a41b6764898c63c820ba2c13cac64f523c43b594d9cb4505e413b7e6746ebcdef5a92c8e81417203627902efab15f2a97b63994e7edb71dda0bc827630b53533ab70fcd3bdcf61e4105d68f419a4178d5730ddf3c5800b2eaf466a638ee90d185d6a5bb39d24296b92f0707aa794eb790417447564b5991e41ab105bbb5da2457902aea4078b5ae80385ed5586f4b2a31011c45309a7ef0e76ade4105d527f5bd854628495f766ac65e4105d83ab34636ca5a772e42f72bc3e3a9c633104d7473ee05ee5555f52e625dab36d83d56a897904174e742a7e583dde4dbb2cca08f105d62b1de63011ebe37a1b5719b9ccfac2f209d58cf58ad2e59f6c99e598d39cba6963c820baafd5d24d4d30d7559e4105d682abe9dcc292fe09b0ba7d4b2f2082ec2b7bc519ad19bf12286db62c9e636c4f205d7a126479ab738f589268cb871b2fc754669e4105d70d3916656c6b685a3e11542b227b42eacf5da96361db1e7d3bbc820ba5a)
    (by decide +kernel)

end CompactNopert231

end
