module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 194 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_164 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 12288, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2adb8c4dc72aa70873b74e659b8ce85b2c5dc847195434839f7a9821a6e23a2269759c32cdca95c734b58bbd0b3719d7d25c108001752881a91779e5e8988c702eb7a9a09c7c56598003670734c5b4722bdb042cdaa948ac7c2d6b1f6238eaba410173f0dc752ee09a0339a73125468e1f26753041b8e47568aa6d6858c0f52b9a7751733a803b90c86659607341cd748ed1250fa5bcc789c2918a5b4020d373492a038a3bba7c03335ef39a706ba9a836163e383de2deba44bab83b67031652a362a3dae894fb7071b144069c5c62cad093878fdd1a83618d07b9d422a1b31d534e0a88d656e7675ae7792988f3818aebbb6c264e0bb6ca8403cda62bade89eae749c0ca9b93ac7f31b67033a63098b0592)
    (by decide +kernel)

theorem part_2_0_165 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_166 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_167 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xb3d9934e155bd2cae4d406cfd4b05ed3b51f558fa3b58da70a51cc66a23ee51871489450b56775f26ba1f9144d62b20ef00d63cd6c7446f83428cef6284194be12a26eca9902f689d4dc252dcc2e3a5307d0c52d5b3dcb05a74c478c5e987511a35e877358eb5d9ea1e5cb502f61db1c6c5acba8064def5a05ab13a56c9156eb2e46ace16a208ce51d935674a51b351b371ad168d3855803b4882e6e32542d589d6629d8ae25af1b9d9b56ace20caa0d188f29ad220af72f4b0d3882eed0ac0fc7496b5c465b4e17642dd8d92db35a0a16a84eaf5b1e09a1aaecd82ab275fa57c409ed50654d766689d26d413da17516d796ab6134e50b82cd9fbb4271c2a475c4717f9cda70a912c68d9051c00a5b0eeae5356b500283cfc800e0a17aa4a3b9ac20ad5d1bb836882a455f55884d3204ccc6b5983108f5a6a1734ee0d1f39f8ab60982102f69dd302624164d0)
    (by decide +kernel)

theorem part_2_0_168 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1f76e9246d128d3946eb5432ebd29966d3ba88d3b5dace1e859b4ce9f5a6d831db11d3b634da5762cb29599a6d55a71aa9931b4aae99e44ce546cd28d56cdd210da55587e721b52ab2311b5298126440b78a534da92865337c33695544bbfd676e49cc00a573ea5e71954012d9a4619632cf87be93b2c01ea25c5cad38dd5c0ed6369ccaa787e94b837245d4ad38ddf6ac09a51aa5d29266db39c11a5185d41bc666ea54bbb62a1803c5be869148601039b5020da6483579c89176481df00c72d200ec7296a8f427ec0e6d4a041d43702af63bb4b9acc1d336662ba0f2ed56ce669b4aea37852a334daac09890591690966d5601f5729f56c10b3725d6a04faae242b4eab6b6649b4e154c6303e1dacbd1a5185d6e4f6d611a20aae442b57c4868007ea05776c7da9cae0c021ed40c41b5f7a2893deb6a0513da87516d73b4269caa465d3b22571d5b8e649eeb3705f80d27216730e514ae78d95ad1d5a412a13120b22d4)
    (by decide +kernel)

end CompactNopert231

end
