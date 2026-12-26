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

theorem part_0_0_52 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x261f0f3398ab54b2d913158dc6dbe7f2309311aadbbbbba7f248e7c907162852b3c6104b2b98a67897b8f48ab8c18315a97fcb327c1a6878b56eb8db67332d68ee90693aeb8246db80d61ab7762a616a324b3b9e47c4d53b6efa5bcd169ca157283432b964ede497c88eb28356e891bb18e678b5479e6e6d3ee2136a1e0d4ba9a0986c3ced67560a0e295597d6dd1d8d3288db7e6ca36dacdbbede662aea377c42d38e305a657f1509511aae3d82f9b5fa33dc3389c0ec036c28b866d28c16939b3600ace6dd989db8e43ca296dc0f9b6c69ad32432233a69316975c6ae5bcb9db18bf4854f283532b8ed21dbda6c379685e3ac1beb9b1e64488d35cd3d5a3c60d60ed684)
    (by decide +kernel)

theorem part_0_0_53 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 8192, 12288, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x24f3edb75cf83af3d22ae51486556da7434c56a8)
    (by decide +kernel)

theorem part_0_0_54 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 12288, 14336, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x15f344992d56460cc769d8f97c36a4c627475ca091cacb19b1cdd960f80730ab9412395b)
    (by decide +kernel)

theorem part_0_0_55 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 8192, 12288, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x618354fdbd69d28a45d32181db3578844a97201691baf9c9f2759abd420dc5107062d20b4c)
    (by decide +kernel)

theorem part_0_0_56 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 15360, 12288, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x154de5e78e166d6da4b384c9eb759460b27bb5884e4a24e5ad7ba3286a53258c12b)
    (by decide +kernel)

theorem part_0_0_57 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 15360, 16384, 12288, 14336, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1629ec2d13313609b26430babadb96a36a990d5523ce7de8c5a8dac9491ba2cd5e2706e6a835a40e9)
    (by decide +kernel)

theorem part_0_0_58 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 15360, 16384, 14336, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x76464992956f52ef64193d2eb6d5d0069edbcea193d2eb58932353599f72d669a86fa9cb70f7516943e4940656472461e7a7378db195c180006f139eedec8fa8c26ab008b3de26727a036bc737893392a87521a3652b2e2b158dd137a5d604eedae3876e752da7aac4b4dd729a4173cea203526727a07697133a8740c3fadb603064f43ac16ecb7edf3771059f240dd6b5762132d524449e375a43b3f6db752b45aa538e4a43a79dbadad25b9612d91250dd2585f59dc6a2c4d51c9e97530beb66321e940aa9206eb3020cf0b4dafafac9ea4ba2d13358a7ac024b193393dd638a646b66d721efc288cd41856cbf0001f8abf9a9d3180b5e74bd00790b20af95393d21b57eb4d92499e156ddd53b0993d0ebc7b7893392a9714c8d43e3433d1127aaebf3a2d36ad696bb0e4bf2d93a1ce38bdf9551357cf333c4922eece4f52036c0dbdf9d1d7bbcb29a92e821602ea14a9b7574195240dd940a8159a0c61ec269288d4e66fdd5a0e6fc67d0346b1588937b1bdee00d8a9c9681dadb6ae89f7a3c1759c9697516a4cdaece6259923a986437e0ed1eabeea9c9491ca981ad6d966a10aa26b1ba5c6392d666b78a2e724ba89fbd720dec672b1970eb0637e73eb6ad0d435c04002152fa56e03ae1eef899c96a40f58612e66c69b7c15f492a4f6b744e4b1ca58)
    (by decide +kernel)

theorem part_0_0_59 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 12288, 16384, 17408, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x96d492cddc8d2d847e410192d2e86bd93b8bb95cca992c0eb)
    (by decide +kernel)

theorem part_0_0_60 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 12288, 24576, 32768, 14336, 16384, 12288, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3543655bace4b481d)
    (by decide +kernel)

end CompactNopert231

end
