module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 162 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xf49f5a836ed4744c47527428fc755c868b88eb02541f7943345c474ec839724345ca963138d0658ad584b0df06b89554d504f46de2714d0274d80c47356695c87be09698d089ec9b02009245c67525fc2744caab04e6aefe7940ab8b4ce88db7a0493677da05745a676d6a3f3b815ab32a19e3fe1b58dd1311d5210b0e3fe82162e33a53ca488b713adcc312a29a7173651ae2d0c1f37a1a2e2ba7641ca9eb5042c5c674a6554d59b0d5d8916acae9e89664bae2bc0a68b56e8c114f3b55589caab89a1cb41b72cbaa682a5e9ec5a971715d3320d3d32b8631042c5cb34b2a54105aae33462bc1a6702967172cd697d2da145665620d2d6709c13ccfed8b8b19ad2595a5ec918930b30aaa816335a4b2a6f1f6d31513beb38a4aea47f53f8519ad2eb8ecb81267cc7dc01abe91004cf2cbe68dd84dfcc66b494354e55646113caa76cc019aee0dc26720bb16df0c56555d6e691fc2cae058cd65750709aab930be059c52575468b6c695f2e5cb8162bc068cd692cafa986730c512915a4aeb343509a76f798406581a3267258656eac272dc682332caf805cedd006bd81bb129c5690da0cd17bd0a49c938a4ae9884)
    (by decide +kernel)

theorem part_2_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x131766d7ab741cba66942e6acd2f0e9156ef52ce3055158b8933c5694c3642bb47494134afa862b2bb1b77384172d5cdbcc9cb0a909726ae7082e5aa997ca85173b902fab8a67356194b229badb33f2b84b5c6502c1c0041841740041541440039ecee3be591cd59cc1d50b0c48b305f7c0ecef2ae2d30658b46e6ea818aaecc582e595c9ba30ac3dbb639ae250bb130ab6b1162e54c2d64f9164f73a72681c6593d5e80ff5272f4dbe6ca9e50ab246be17c4aaa818ef75cee55fd236325b49bc5e928658de0e3ba0ad42e4aac2780cac1849824c88a59c5419547dedaa40cd2ac68cb00ad17d7ddb2032a2d2baa899b15ccf0148db01b7af00f16acc5943d73158acbd09b5debce0345ee51657be516e2f57a49ea2ba76870ed52b449c9257607338459a55523c952b9197c840a17b94e4cd9c98e7963fe0e2f595d048ab46b4b8a162f53b339fc28acaa4bb6587240c25d808b8b8097968068b47a79c549286d098905944c4)
    (by decide +kernel)

theorem part_2_0_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xb1dbdd1a67628df7355b20db682f68dd575f18c37da234e50be04468b11fafd0dead47ccd2882eaf6fb5a08d10558131c0b2680aea61a2d69c47323dfd5a653aa0337a932b35fa3ffc1cdec0bbb4ae4fa675449b12174165e2d87d39dffdd3e32959c55c7dfd0ec87cdc9106d68de9d20c2f52abbf3320bea17a9570918cb4c1bace0bb26176cf6b04195ed8c267dee08f5082e95070dbb502f12aea0bb67c6d5cda85ea13a5a8f26c4ccf8da85c6fc8f7cdbdacb918a80cc11eced2f6b15521f1bd627b9ac48756b26f64f4a6a09ed63b146f56ad9cc4f625d69b9)
    (by decide +kernel)

end CompactNopert231

end
