module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 157 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_23 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2bb37f9221769a4aa8edb89276b864b775bba20b37a5d2f3525ac39ddca2cde92bacc99c224d2ac466b8170a6768664d3b66587bcb980794e2b496d536d31846aa893757dab676fd7ce7a79c969316d107db50dd6b0492d257530c7ad1c5e955350bae255fe77186cde2f5a5d724e392f0a64e64c88aa8c92ae94f40cd2a8121c8a4348f32dfb4d574ebba5e3106564f62df576553734c17a46e934e8eabd1330aae0db26d98eabd133885d22ee3be6e75a5d74fa33f64ce510ca1c6775082f4ab05738af2c1866a55721c9b93c073534e4c701bd37ed27a9280da4262c1640d0bec691815946cf363863f46a6c531d73576cb9eacebe39a07252420b804c234f2c66e7a054955e3f38a18142a2aadda459c18eddc7b5f8a482492a92175fc7bdfa80155a3193c01a594bd4175bc2991b1f71f84bb942f52adc392e63dc8574bd40bda97521ed4eb0899c958f5a3c7e4ce32d5698af505d2bd185b50334ab19a4179ae0b55ae4730b92aa65f5882f4aa9ad84334ab1a57d5ae40bd2aeb72fca5374d650f28551d5da14d2456366f4c82f4ae157259f718c9e9dd973ca057ca292cac38edb62d52b312f00eb36f4ef8a4819672e6641c94555a68616d8ca8817a8aec4dc8)
    (by decide +kernel)

theorem part_2_0_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xb1c1d82f2633872593158dd3c911744ec82262b1bb1445f24c46ab6d6c47d05580a5f5c371c54974260c1641b22918556beb891ce291abacbf2c9013040b143771a5a81e9765207f5c9770f51b16a486d69e5bd23c52abd466d33a19e290ba9c0b24c426b7d9315abf7eef47249d520614c46aa8f231a4d0f9ad004c4ca99c543941ecd23362567d08714aad987848b44c46ab7bd13400630d6d36571a2554004e7e135193fb3fe3f758e2c524350a8bf64f4b594678a5566d85c02761c45531385d4e380cea9e1a518e46c56975cbe110c01545af162c0e8e7d6b31b0048a2d5a654d710107346d89c4eb6306f6e4f013c19b5109668ad271cb34f4cede7d4342dafaf16ad2d8c12f394d5906db4300afa8e2d3bac4)
    (by decide +kernel)

end CompactNopert231

end
