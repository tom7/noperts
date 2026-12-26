module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 70 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_298 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22784, 23040, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x751ca417895881766ad02f6ab018ff4fecbd3b6b59e84cce739ad2b7bd3cf6f690619437adea373376ccaf20c2e8ba41b3cbe698eddb338cc09ed0bb0137fbbfc178bb8dad81da191540568bdfca7d58f6906194425fe8a6b53c39d1c8bbc830ba14)
    (by decide +kernel)

theorem part_0_0_299 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22784, 23040, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x231c158da812b80e6479bb842a94e5fdb06adaaa6ed28282f20dd5bbb546e66ed995e4185d94a2dd66379154c7ac23ac09568af5a8cdacaf217906e8d09323cd8a707636a04ac45bdd3c59f7be4000245b48458bb44cf4665bda4186580a0ff61fdeb1a2ce6f4d3939736029736bf99bab980d6df5627e60ff3da41883681b6149698d9fa737abb2e81bc81744015ff2fed64ce5269247b560d247dc714dc93263da418658dd70d66f20d54cebebded38d8da159ac5a89979061741)
    (by decide +kernel)

theorem part_0_0_300 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 22784, 23040, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x819353d91119e40ab136fb7b262b3c8154d271266253d6ab386818328153c830ba739b846d2735bd3d9e4185d897b0a3559be51beaa49de4185d78b9484385ece35da3b798f18a88f185d10f06b7b1e1b3c8154caf226444395c3296658ca8ad3c830ba8fff985175461aeab3c830bac7ff5700d29757b72b5de4185d07b07d893b1dd559be51c2f20dd894faa9ce58e893aeda5de4185d70f06b7b1e1b3c81561e0d6f63c367902a9adc03203e2aeca3318e5192f20c2ea43e94a5eb636ad5e4185d6796b4cb116aeb32cee1d42cbc830baaf44740ce7b5bd3d9e4185d6730693a74daff5cc51e066fcbd1b2b8478c2e8f51c5c4ec8754f6c9770bc83762db2d486abd9e6376bf70bc83759)
    (by decide +kernel)

theorem part_0_0_301 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x751ca417895add0af1431e6d05a1d4bdd853417b44ec011fecfe33ff6fc5dea70963250c5ed2faf746b33317b44dc7b483106d0c2d05212ed594a9e96b2879061744)
    (by decide +kernel)

theorem part_0_0_302 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16384, 16416, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x48017f7a8179153dce66511a412aa8e12f7ac2e0496e254928cbc830ba38a4b5cabdbf267154a530478c2e8d09323cd7e2d7e7979ad664ec576a1ba53dc6e39946f7060aaa594fff7b4830caa8f8ddc32952cb331b45879061743c8c7b931bc8aa4ae95f0936a4cdb16c9ac3c830ba0a)
    (by decide +kernel)

theorem part_0_0_303 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22784, 22912, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x43c1adec786cf20554379d5aa9c360ad69b0db29ad4f20c2ea4d8d3627ab16da36f644c72f20c2e94c7868a716350d1b6e5543c830ba0c796e718d16596933c830bb12bf1697bbfc7eca067906175c3c1adec786cf205572a793918ced77978b77906174d3c36410558ca6663a8d0f20c2ea1ffef5b80948d725e373ade5e4185d380137b8b67eed64eb39924cd688f185d1a6393397365782edc92080bc83762d32d466778bc5e9e64723c61759)
    (by decide +kernel)

end CompactNopert231

end
