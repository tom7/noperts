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

theorem part_2_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x262ecdaf56e83974cd285cd59a5e1d22addea59c60ab9cda5b0a2b399d42bb47494134afa862b2bb1b77384172d58667082d5a91d726e3d096d0aa997ca85173b902fab8a67356194b229badb33f2b84b5c6502c1c0041841740041541440039ecee3be591cd59cc1d50b0c48b305f7c0ecef2ae2d30658b46e6ea818aaecc582e595c9ba36a2f621c5665626156d622c5caa4ab2e3bd1964f6ba72681c6593d5e80ff5272f4dbe6ca9e50ab246be17c4aaa818ef75cee55fd236325b49bc5e928658de0e3ba0ad42e4aac2780cac1849824c88a59c5419547dedaa40cd2ac68cb00ad17d7ddb2032a2d2baa899b15ccf0148db01b7af00f16acc5943d73158acbd09b5debce0345ee51657be516e2f57a49ea2ba76870ed52b449c9257607338459a55523c952b9197c840a17b94e4cd9c98e7963fe0e2f595d048ab46b4b8a162f53b339fc28acaa4bb6587240c25d808b8b8097968068b47a79c549286d098905944c4)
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
    0x58edee8d33b146fb9aad906db417b46eabaf8c61bed11a7285f02234588fd7e86f56a3e669441757b7dad046882ac098e05934057530d16b4e23991efead329d5019bd49956cbf90eff9c937b02eed2b93e99d5126c485d08e7b391faf28de8540d96065993aece35e1f36a441b5a0b33082f52abbf3320bea17a9570918cb4c1bace0bb26176cf6b04195ed8c267dee08f5082e95070dbb502f12aea0bb67c6d5cda85ea13a5a8f26c4ccf8da85c6fc8f7cdbdacb918a80cc11eced2f6b15521f1bd627b9ac48756b26f64f4a6a09ed63b146f56ad9cc4f625d69b9)
    (by decide +kernel)

theorem part_2_0_45 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1bb1d566a573942f6a1d85578e7de79a9142d5a9d8f93d9a66f70469c41785af989c3aafbd9c8f6882e9098b059003290b96285ed580b4e87b29dee837b5617601b189f722647b19c1a50b54375a65d6cd91cadf50bd42759cf364d430aa5ab566af769951c708154310412c689702edac617b44eb90c9d750abe6154a91419ba364c385ea54ac61531d9af152d9d22bd2ca17b56a15af4f41284154c403914217c5a05ed13ac84ab352d500cc895724fb57656100e27b1490da5e2f55dd20c4f629d8c25852c313c8d289490baf0b4a158caeefcfb090ad386e27b1499738cead9098a4bb1169da17d6ee0daf105d718f33795f5a05ed13ad9bd4213d8ab41a3763d998205ec13b051ead7af6f46bd827642419d20e36bd6f45b289ec52656e484c582c93)
    (by decide +kernel)

end CompactNopert231

end
