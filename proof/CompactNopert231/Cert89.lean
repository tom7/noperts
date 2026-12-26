module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 89 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_416 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19584, 19712, 23680, 23808, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3f4328550eebbdbc85e456157ccdbe22d0b87902ac2af99b7c45a170f205533dd19ca32d74ee5dcdd1390f4f20c2e917cb337bcc4395349bbc830bb12f347425db8966ed9a46a1e4185d659fc8387614e65c538fa692629e4185d067f44e431ce8394e651d234bc830bab33c972f62bb9b199e4185d6947273ae6a4eddd8bb499f19a9e4185d04abbda1bde621ce8e45de4185d89772a59c9ea1dc659fdde4185d63aeb265b6f188b8aa32887906177e500022a0cf3a0dc5d829cb5c7ac2f20dd34e8715f727272a69377906174274586d3b0ad25bb34eccbb633264633af20c2e9ec388fe1d7689146f205d8fe8d136c68b7b1319e4185d68bc1185c6e877b85e457aecd843d2caf5202c5eb017906ef5d9b08202c5eaf58ec3a08f185d1ac7c147a1d3778fd82f20dd8ae45a5e2f7071f71bd21d017906eb8cc8e57b8d8677902ae613410d94b5ed76ad3ddb3b8a0bc8374fe1d65d75da24579061762b2758b2b719cbd86c17906eb3ead90c27180aa9e63ce91110e88f185d03bb4002090c979edb69abddd5ff6c2f20dd8b50a134c2f1aa49f73358ae88e36ab524879061763)
    (by decide +kernel)

theorem part_0_0_417 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23552, 23808, 16416, 16448, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xfd9bc5a42b7b66d217915)
    (by decide +kernel)

theorem part_0_0_418 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19712, 23808, 24064, 16384, 16448, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x8127f77f1496edb6b610352fb296bbb769b4b7b4830caf71d0f1d0bdef12d16ef20c2ea)
    (by decide +kernel)

theorem part_0_0_419 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19584, 23808, 24064, 16384, 16416, 16352, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1b7d8e3768cb28e093c7a12f19edc65865437a081978aa943c0309137ac7a1f037902ec)
    (by decide +kernel)

theorem part_0_0_420 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19584, 19712, 23808, 24064, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xff5bfacfb3b9155b9b5406f8b1774393df3166c2c3af6906197424c8f3602abfd57f7080d79af430c6e0cf18e219b9fca0d720579ed20c32f5e5aadeb9ea8f6202cccef217906e8cf8019a82e9c51db338cc0de40bb1df58bc83551)
    (by decide +kernel)

theorem part_0_0_421 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19584, 19648, 23808, 24064, 16384, 16416, 16352, 16384, 16352, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xfeeb49ae47697d055df59c77af563a439a1bd040caf6a16684416963f2179157b3569ee1755eaf75ef45c85b4f20c2efad910979dbde82e553d202f20dd100ea9180389edc4f1c9f13cbc830bb12ec8ed2b59aee6c6679061759)
    (by decide +kernel)

end CompactNopert231

end
