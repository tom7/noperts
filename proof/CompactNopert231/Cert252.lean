module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 252 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_124 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3740be0cb38ab0506acabeb5572c300e57b8cef209cfb0927925eb167259da8cc627bf1c50237a9a6e2bcf1c68604c5e1e736640c2de5cf71021a8a4d17acc594a06edccb17ab514d01a0ab01109fa6f1798ae98da225274d59484de5750da8a9023f0e160d1d5fff31e97a01cd183dc5b62f6974b70429e2ae998aea4b7a44059ce262ba4ab3e985cda51175d2ea962f72e5a342032c4f702f81153fb68bdc62ca671b3882162b5517116aee29962f5426370f5ecdea1f155122f315eeea35dbfa41c5e65b888d141f119c67d0e099b0cf8acaee70ad29d164d22f315d883ed4daa08d7195e423375aae5b420e1d1b1a29a6e696661b38be8d34a6867b55ea634098bc3cf71f91cda72abec2747a46cf932637b4d686534e0e6cb5ac3c8823566562ff0f50ee7e095f97d221d54f514e83dcce400efa910049a0e6aca1d52236e9575549dd61d1cd0715d44b2ce6031021a0e6bb0b78461ae21957457f622cc1a717ba6433b1bd29bc829a2e6bad192d8456ad51e1869a1f52b56af611af5b79c13407cba1b35650bbefa73c5dfd4c20d8a35650ba9c4ef2ccc16faf8d7175d493ee4e69c5ab9b9d4cca7bf176f13046c5657bc98d0c96c23456a95ed3cb17b2d0b16add884)
    (by decide +kernel)

theorem part_2_2_125 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_2_126 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_127 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 16384, 24576, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b3f8e922c5ee6bb9b4fa770051db032dec7d0a70e280415ee69e2f22ad9cc195335d942bdc16bedb387c7292e204bf6f9570ee78691a816acad779f46abda1162f53e5b670e4d98e1c502f695db63c88af72a7387b90f63328d7942eb8b4ce1162b53f5b2d12f960f354a1a2b02862f6ae4e0f3a30130b879bdade0c2e3abb90377075a375f419c7081d29e79c20b4e97e9984c2e1e1b4cc8aa830b567750623a419da14b8f8ce04c4e1e7e8a7830b8eaafab185f042e5ea172cae949e8f6a8205a753d5b30989c3c1c86c61e6ab6855483c6eb9bb82f03a93eb16ace193b9ce704)
    (by decide +kernel)

end CompactNopert231

end
