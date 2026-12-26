module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 11 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 20480, 24576, 15360, 16384, 14336, 15360, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6ac22986598c34815)
    (by decide +kernel)

theorem part_0_0_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 20480, 22528, 15360, 16384, 15360, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f12e39bb0b9f4bd97bb18092b8e64f06d76d82647499ad4305b0008518b35f3238124934854bb274fc32905699a86097ee5c79394e69181d6d2141986532f385c99919b5666d98b9b12359eba1d04d491ca1e74d290dee2e3fa828d2db6246aaf241352472990145b99b02b4a2d9873481d5324d394c6a02ae00b6aa4a5d6de91e888cb4b5b0e0735a412a)
    (by decide +kernel)

theorem part_0_0_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15360, 16384, 15360, 15872, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf70fb707f43cddab98d958327deec13691ad639290095b6f188c95e4518075d97039290ea)
    (by decide +kernel)

theorem part_0_0_40 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15360, 15872, 15872, 16384, 16384, 17408⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4000d11ab87c63f3209d0008703f26000c979ee6267240e5)
    (by decide +kernel)

theorem part_0_0_41 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15872, 16384, 15872, 16128, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x100033eeb13144ba0460a084a590f979e485e20f889a86096280c8277a247550290374c0c530406408e2a89a86eba87b90ae2c3f0203003b8b29a1c948742)
    (by decide +kernel)

theorem part_0_0_42 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 14336, 22528, 24576, 15872, 16128, 16128, 16384, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10f524e487336d47542a9230ae8734a1d)
    (by decide +kernel)

theorem part_0_0_43 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 13312, 22528, 24576, 16128, 16384, 16128, 16384, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4031b693762ffdaf61cd4875504b959c2180a6d3226a1ba98c7d9656dad088075d97039a90ea20c2ead3ad67ed14fca211350dd5d57e0183c6074c86a9b4a8f2b1a901559644d4374879b357327f920e6a43b0003f7f8bccc293413052a461fbc16813489a86196411987d6c5c115340dd70055c34ade9e7cce6ae89a86ead5e01968990d500c8c57cbae2018734aaa004c6ea9c5c768604e2d8891cd4875c51ac7b344d4ad4db327b0a4d24b35206ec037b732a96c12a89a86ec0002947cc781e2f8c9309d327d8a912d45c9f6bd96a26a1865e4914282aa9021954daeb2b02a26a1bae408e3042540bd6a89a86ea3aa94dfc5bdcc18d576d40e6903a212f146963c5c45599977355ca7862b7ae5026a48e530015ad768bb425cc40031fb1184dec85d4a9a46095a495c75e2db25cfe37e8a01348dd4e79a6986cabd7a4e8ce2604d491ca09)
    (by decide +kernel)

theorem part_0_0_44 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨13312, 14336, 22528, 24576, 16128, 16384, 16128, 16384, 16384, 16896⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10005afbb1572d3eb6eadcb8ccf2c5118a967689a8619608cd1cd5354889a86eb5d979afc480075d196f0006c9cafcb20fbfdd562a681865809eac6963973951350dd8006ff16f96092f470eb6ed8694135944d430cb02f54eeb4eeaa28e6a43ae13220a3d8c73521d444813b09020aba226a1baa0043ff2d6448f00e8de25629d1350c32b90017bb6d30d99fe91ae48a3c524c37289a8609600051be7730166100c7f107064dcd62c20c5eee2f6176d1350c20b60028f8bc797046ab573f8d4308977921ab8a6944d49186d8016b77935b2154426a3246ae56844d430cb216e20a3d8c73521d5000448e1aae9ac4d4f02d1c9513465505421029889a8619616e20a3d8c73521d563584e9f8ab2e3481526000d9b4dabb1a156351d94353ddbbe421a3ad1350c32c0040f6384af4912285f38abcce6994a26a18658001cb73fb6a965029a54a675579bb17a6d8aa9c44d430ca582826a900c6daad432e1b69e4c92c89a86195e051c73ea6da31d4b4bcd2303a448028e3858f147f54b1744d4375400965e181afa93a1a473db024653bbd91bc37289a86105ae1)
    (by decide +kernel)

end CompactNopert231

end
