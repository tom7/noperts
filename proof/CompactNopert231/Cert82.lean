module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 82 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_358 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22624, 22656, 16384, 16388, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x70d53a5241d86dbc5d84d98d74f20c2ea67305ad7c3a4307db20da9b314c931e4185d8615f341e294e297b23686e46f205de2cd26a1a5bea7b5aa7059a46f205dc013c71dc5a8a5067e4967646f205d0c4fa174f69c0d974d09f348c9cd6f20c2e8e833482f1aad4b907e9455c886cdaa690f20c2ec410e19ab68096656bed1969bde6677d8f20c2e9f1ea132f1292bcb35b3de12d055bc830ba4e2e8e34cc853ef330ae7475217906ecd32621493662a5d33e8f411e30bad4375405a1df4b58b30de1a605a0bc8374c7b8f58384f53f58798c73be9bade4185d4406649a0058a5acb461a6d79d9e063c830ba1101993680162d6b0d1869b5e767818f20c2ea671489b3151b363d1bbc830bace46d56363894eb236579128f53c830ba0ed46d314b8598ef38f4dc99237902ec5e772ad84a4c0a6696f89ea5e4185d68c36a8168efcb5164390d605217906ea6cf016d7b399b05db1eda8b32cc9b1e4185d515cf10008a513f8e3bc97316e88f185d5a7cdaca1f066762106d7d40f4f20c2ee61472dedbbd77970c7257b1aa1bc817415fcb6102cd6af6e56bbc830bb3ae7d87356ed3a7154651037902eb4437aadd2d104307388eaa75c74a7906177ae92153cae301bef4ecd865c505e41ba78b2b95e5a6ed7e14c6de5490bc8375a1c12802995725db9a923c9790617489eac6fb0f0d07821400dfd57f2b5637902eb)
    (by decide +kernel)

theorem part_0_0_359 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20000, 22624, 22656, 16388, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x622179afef5f3923c8156ad304516e2c5985d0a0a4091bc8175c)
    (by decide +kernel)

theorem part_0_0_360 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22624, 16384, 16388, 16376, 16380, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2ab462d18c19ad12c7bd16e16d09ed0bac919654a02c297c1eada96653276f20c2e8)
    (by decide +kernel)

theorem part_0_0_361 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22624, 16384, 16388, 16380, 16384, 16376, 16380⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x416093788468d5869a83c11a81aa8d369bea39ec7a8333bc334229e4185d083be1ebe9ccc4c21a3fb28f25d485c79061748)
    (by decide +kernel)

theorem part_0_0_362 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22592, 22608, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe6bd889f7659ed0aae2151f28504f0cfbcaebf36f1b16f20c2e8e898e139a6939602f72b05b60b0205ed5753cd0c76c68859f0e3480012279f7817b86eab723855e7f691704bb5a00088ec37605ee1bb6e06461367335e155c000da5b6236ed7c85ed57d5942666cb321d1d510dba8a505e41ba896a2e41dac8d00d060d40cbc830bb29c43bc20cbdba19f7b31aa1a509ed0bad020fcfa5265c12195c4cd2679e14e8338f20c2ee422e4178d57a60a251dcb6940abf4baee2f0a3617906ec8ae8402aba39fd1f5e0cab8a9437902e9cdb3b1a37a9ac8b2b91d1f2f20c2e99b70cb06093a7930e317e7ad38dbc830ba4fddbdc335187a3197c7a8d9790617630f51531ba80c4d6b94e21e4185d688371704691a41ab80132b57632e8e363af9b91b288f185d1199c6a8b2b55e3c1baafe5e97906175a)
    (by decide +kernel)

end CompactNopert231

end
