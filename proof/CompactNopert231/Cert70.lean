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

theorem part_0_0_298 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19840, 22784, 23040, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x89b7dbd93159e40ab136fb7b262b3c8154d271266253d6ab386818328153c830ba739b846d2735bd3d9e4185d897b0a3559be51beaa49de4185d78b9484385ece35da3b798f18a88f185d10f06b7b1e1b3c8154caf226444395c3296658ca8ad3c830ba8fff985175461aeab3c830bac7ff5700d29757b72b5de4185d07b07d893b1dd559be51c2f20dd894faa9ce58e893aeda5de4185d70f06b7b1e1b3c81561e0d6f63c367902a9adc03203e2aeca3318e5192f20c2ea43e94a5eb636ad5e4185d6796b4cb116aeb32cee1d42cbc830baaf44740ce7b5bd3d9e4185d6730693a74daff5cc51e066fcbd1b2b8478c2e8f51c5c4ec8754f6c9770bc83762db2d486abd9e6376bf70bc83759)
    (by decide +kernel)

theorem part_0_0_299 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16384, 16416, 16352, 16368, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x751ca417895add0af1431e6d05a1d4bdd853417b44ec011fecfe33ff6fc5dea70963250c5ed2faf746b33317b44dc7b483106d0c2d05212ed594a9e96b2879061744)
    (by decide +kernel)

theorem part_0_0_300 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19968, 22784, 22912, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x7b9ccca234825551c25ef585c092dc4a92519790617471496b957b7e4ce2a94a608f185d1a126479afc5afcf2f35acc9d8aed4374a7b8dc7328dee0c1554b29ffef690619551f1bb8652a59666368b0f20c2e87918f72637915495d2be126d499b62d935879061741)
    (by decide +kernel)

theorem part_0_0_301 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19840, 19904, 22784, 22912, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x43c1adec786cf20554379d5aa9c360ad69b0db29ad4f20c2ea4d8d3627ab16da36f644c72f20c2e94c7868a716350d1b6e5543c830ba0c796e718d16596933c830bb12bf1697bbfc7eca067906175c3c1adec786cf205572a793918ced77978b77906174d3c36410558ca6663a8d0f20c2ea1ffef5b80948d725e373ade5e4185d380137b8b67eed64eb39924cd688f185d1a6393397365782edc92080bc83762d32d466778bc5e9e64723c61759)
    (by decide +kernel)

end CompactNopert231

end
