module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 214 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_237 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5eee5e22859c553bd9961bad58b11aae8ee11b8e714946eb2131787a1cdd7aba6772052cdc675f65c5cc732aaea0035bb9bd46b018b3919d2c7177a966d49052d4c9cd17367e6b6ce42d1ac6a3500196d903001659c60d30f584ec8c8e21486615630e0d2ba8d608d826f17da6a445760b7c76b6770b0f0033221aeb238c1a831752d4d7300b21c3821a712bb7d5ec0354a480398dd0088acc5776a85dd57aa091598ae860c27e882162b55dcda1a1d2e285944ceaf76922a5362018f59c021104fac464b3165371b0d0038279b7553355084c933431315a0c395c2cfa4952eee9f029a702ba76a38750a431a3055acd614ebccd38c1d850ce1c567d4b132a3f02e5d1294879018d182dd116dfa9824526569b680e1038ea8e05aaee1a2b4187282f2a33b711bee382185b9b5f456dc44a6795306349a34e3068ed8e2)
    (by decide +kernel)

theorem part_2_0_238 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_239 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_240 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x18e66336836a555d3a67cc834c4a375ba6cb8aaed1440b149c6eaac4dab2345a77621e329d33c5aa7c366af8ae5dee92834c9e56c4e61c9ee46884cadb661552faa6271bac9e5c97ed50bde0916a4c39462f931e6670b3301d31efdd9d3169c52b8804c2e1e33a1dbd58b6eb88d80b15c6cab06008fdd57d266d49441abb9ab20685c3cd0fac4e91cc4f72545837d00e99c9a29535cc00be9fa0ed71aa57640a4d2baa6c9db0a6d289d7882c4b3939d3e65187a952cdca87bbbd9966d54d6281c67627ad9332a650ba647136a80433f441072695ce53e26fc0cd9903b238159a40a341fb3647314569f43234c4bbfe4abbe4e38c046c539bb62731456841313879164cb4b24f4fd50601c33695d4d8a8d2d7d5241c9c574b30b2d2a61d4e3cc7f1b6dafb3e0b27345287084663c7ca2e3699e71c9c575eb31a0e6e2aa6a779166e54754b5da42cdaa9fa3ca3db9745b0e995509b1735dad2e0839b4aeaeea5b2abd34c0ae9942e90a4504)
    (by decide +kernel)

end CompactNopert231

end
