module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 241 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_87 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x242f18ab0c8215a60ba1dd9905a55634c9c4d5dda271119e750b398639d5131432c6f0962956a5aa01f8e6716242e9b2c2830d7201cb28a921b6367e7886c430b546752ae2ba440b4cb031f2349b4044bfda5706d8b26a5d903e449587d52290ab0f29b9939af15556ed84dcc68f240128420c44a62d28c56b2bb7e96e8f7350a95a90bb18672c218f4c0342a16514bb12b9d9538a9889604be35569401e91ddac35f3009b4b5e709934629678f79c098b0593813160b277b69781d77675b73c1b7627d72c5cd0cade2f52fd4b13055665acdb32b7245660baa9f3a5c380a7f4ad82f699d87387f90e45142a99ed7cdc8151958c9c6d833c9b05a55c7d8ce470bb3a12d04ac5262bf317c7a237c01e2a632b130a4a4be0446695c57b2ffb205ca2ba236b1dae324b4315ee5c404e52f9d3944e58e44ec17b8cf8fb9c131c0b38a04c702c88)
    (by decide +kernel)

theorem part_2_2_88 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7076b6b4ae69d2c56dec407489518e76c566286d7c699830a8cad1a91e8cf7b1d4f2672cc174b55a6fcb3386205a933acf54cee30698882ec75cb351ed8d0616a4eec5366c3695caae99cb633591c2d599d5de3479902d32a79224f85aae40b4e67812e8d9fc243960cd1695e1b6c8bdc7f5d36982ab3fa39d3c19a2d13b26d9c636ed3477136b8b17772c5c676146b26589a2e5645b4413160b2ff55e0151a60ab10e7300b6613de3b8982362a3066122318eed30f017316d2720c4e57b8cea5736693c5451b1515d5798af66250b4aad4bc161a8c154ac8e54f7a62898882f8f5f164f6a985a65e65b171d270f21c8e3157103e4ddaac2808001d2aeac10ea2f8d1a4e2be326746ccad47dd9e677451557c5c62ce00f591098d0593bc2dc412bc354e37d339a2e0be3ecbc60)
    (by decide +kernel)

theorem part_2_2_89 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x8457393f0c8235662ba2c9b574baa56995801053cfd00ed6756e4e572ccea5d14e8a15cf176464ae527d5cd398a1b5ead37c3818716b4d61d16f7d07e68e48043a2d31436a8a71db8aae3542cdee76538c8a35bc16dcc874dda2e315d8f33a348e1cfa858b95806d13aff038995ee5460527a116717ba74fcfabcfaf14b40e8e59b8cec4c3ee13e2555e76233632b37c93abe3b8c40bae338af6ffaa46c5c675409b076ed632ce467c4cf8d1aa16678ab6870ce98659c558887aca6aa5dd55815cb285d18e0cdcf176a05ab2ba6429172191bef450c5eb75a275dc845b42a99828dd59761a062b33af5ab838f2715182eb49e6cd4db65205cb33ad984ca5b474933c6591bd32e63d067b5619617112ca531e69a817b8ae9d6419168b9338f471466fd7077c05ee6965919b344edc68dcd964fb9d86c976bef6ee6aca194b5dea9d142233b1175c2e695d0c47a915ab5537dd75475d9e17b09142f6acd295ec7ca0817ad50e18a2c57b50b17aa84)
    (by decide +kernel)

theorem part_2_2_90 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_91 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
