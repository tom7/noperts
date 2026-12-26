module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 14 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x76464992956f52ef64193d2eb6d5d0069edbcea193d2eb58932353599f72d669a86fa9cb70f7516943e4940656472461e7a7378db195c180006f139eedec8fa8c26ab008b3de26727a036bacdeca4f4aa87521a3652b2e2b158dd137a5d604eedae3876e752da7aac4b4dd729a4173cea203526727a07697133a8740c3fadb603064f43ac16ecb7edf3771059f240dd6b5762132d524449e375a43b3f6db752b45aa538e4a43a79dbadad25b9612d91250dd2585f59dc6a2c4d51c9e97530beb66321e940aa9206eb3020cf0b4dafafac9ea4ba2d13358a7ac024b193393dd638a646b66d721efc288cd41856cbf0001f8abf9a9d3180b5e74bd00790b20af95393d21b57eb4d92499e156ddd53b0993d0eba3e193d2aa6f4689127aa87c6867a224f55d7e745a6d5ad2d761c97e5b27439c717bf2aa26af9e66789245dd9c9ea406d81b7bf3a3af779653525d04f818c67814724aad6de1132224b5597a240d125aa018c3d84d2511a9ccdfbab41cdf8cfa068d62b1126f637bdc01b15392d03b5cc0709629eb39cb4644e4b7516a4cdaece6259923a986437e0ed1eabeea9c9491ca981ad6d966a10aa26b1ba5ca38b47361d4a49eb43a89fbd720dec672b1970eb0637e73eb6ad0d435c04002152fa56e03ae1eef899c96a40f58612e66c69b7c15f492a4f6b744e4b1ca58)
    (by decide +kernel)

theorem part_0_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 12288, 16384, 17408, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x96d492cddc8d2d847e410192d2e86bd93b8bb95cca992c0eb)
    (by decide +kernel)

theorem part_0_0_61 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 12288, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3543655bace4b481d)
    (by decide +kernel)

theorem part_0_0_62 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 8192, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c361e514f61b1972a91572401b63be8130d8793af5642c97f9c634e9d9099ca2db9faf2d7c65a3271d1328adb653e4d6cb572aac21841a8e659f38dbf1282d268d86eb28cbd9a244569b35c12924bac4368e90ae3364d28ad268d83b79a)
    (by decide +kernel)

theorem part_0_0_63 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3b3195a2ba7a464b4b8db7c5376769137f702862b4bacce730b0e72d4d98f0b0e326eb94521944)
    (by decide +kernel)

theorem part_0_0_64 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 12288, 14336, 8192, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc1b548cf5f56d2f47b7a2cb93d219722b2f22c393e3e7b01691baee7476b9d17a46425d2849ddc36d6e6b0e0c5a420d4b)
    (by decide +kernel)

theorem part_0_0_65 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 14336, 16384, 8192, 12288, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3a1b5fb63c44b4e556ba86203b8cb524a3a605a86e87ce2584db5c8923981cf6bf205b90f729e68c991d12af91c18b5081ab)
    (by decide +kernel)

theorem part_0_0_66 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 14336, 15360, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x78fa1e36d065d47ec19292eff4a82328148d56b2d5533564f8fad72664d72cea9246195253b9ee790578554921744dc9afd8b35524a48dd9c5acc9906a42a58)
    (by decide +kernel)

theorem part_0_0_67 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 24576, 32768, 15360, 16384, 12288, 14336, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x33dcb36b0b3d5ea5006a211250dd96202137750286a9)
    (by decide +kernel)

end CompactNopert231

end
