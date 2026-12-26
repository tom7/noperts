module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 15 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 8192, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c361e514f61b1972a91572401b63be8130d8793af5642c97f9c634e9d9099ca2db9faf2d7c65a3271d1328adb653e4d6cb572aac21841a8e659f38dbf1282d268d86eb28c3f3a25c4a9b35c12924bac4368e90ae3364d28ad268d83b79a)
    (by decide +kernel)

theorem part_0_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3b3195a2ba7a464b4b8db7c5376769137f702862b4bacce730b0e72d4d98f0b0e326eb94521944)
    (by decide +kernel)

theorem part_0_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 14336, 8192, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc1b548cf5f56d2f47b7a2cb93d219722b2f22c393e3e7b01691baee7476b9d17a46425d2849ddc36d6e6b0e0c5a420d4b)
    (by decide +kernel)

theorem part_0_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 14336, 16384, 8192, 12288, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x19c42b85e2bbeea81430bb8cb524a3a605a86e87ce2584db5c8923981cf6bf205b90f729e68c991d12af91c18b5081ab)
    (by decide +kernel)

theorem part_0_0_65 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 14336, 15360, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1e3e878db419751fb064a4bbfd2a08ca052355acb554cd593e3eb5c99935cb3aa491865494ee7b9e415e1552485d13726bf62cd549292376704349a58)
    (by decide +kernel)

theorem part_0_0_66 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 15360, 16384, 12288, 14336, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x33dcb36b0b3d5ea5006a211250dd96202137750286a9)
    (by decide +kernel)

theorem part_0_0_67 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 24576, 28672, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1010e378fa1d382ed913929d5fabc5e7bd17d90697e6273948d607b94a54e480cbc73d02a35a14c73da158d2b43226f0bad33846632a893d50ca9fd4bfaccbdee9ff322dc866a43a4433c6a98de855c76be21558741619d444f4064a43aa01cadc1ae55511250dd0a05ab072226a557ce65ed1ca5db78d09c73521d69a214f98eb4700f70ce89a86eb8bc98309c99c0a19a90ea05e300bb9a26a0bace7d4d9ab27f83db7ee19a90ec1a339afb96b35215645ade65a8043d54c89a82ec81b7b6bd6ea2226a0ba9b6aec2bd204b0554903743366df4269aa481ba02e4706e369b038b461cd4875e664e543a0d1b50cd4876000fbfdd115c3c0c56dc9a4d9db78e51350c32dc4dfb98d285588f256419b703342aa681ba8e415b9c8e4ee051cd487479a45b1d4f80b2bb226a1ba59021ccd2840576191350dd33cc8366940d5723a45f238e62008073d9b039a90ea5abc23ad1321aa018fee5fee403d8962f67de083c2683d2c60a0e56d522d2af3767fab6068000ec462cb74e4f52503d540dbb356e45d11350dd58b248a4273c7a2896da688f52a800131fb5b44e4a1ca9c30003e7fb72ef2e2dea555272111857cb9489c943969d9878d0a1ab1c0056f00d7bbf137ad0b34e78b90fdca2725065cc114a4d02a42b189c6630dc186007bbdd1250dd6a5eead7411944c9e3742a7661e34286ab)
    (by decide +kernel)

theorem part_0_0_68 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 28672, 32768, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x70ea19dac6f1e614270dca5325202ed20395dc9252150f1dcb9675e4bb8e98327a5d68dab37b4a414746ca9202efbb985469af319d3028e4954393852eb7bca9c58c43be490ba2055abe240bd0ab859b3199f14c327a1d4e2dd531a14b884bae2e75530e993c61954299753ad5131aa5c)
    (by decide +kernel)

end CompactNopert231

end
