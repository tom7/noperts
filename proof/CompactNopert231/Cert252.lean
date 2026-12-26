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
    0x6e817c19671560a0d5957d6aae58601caf719de4139f6124f24bd62ce4b3b5198c4f7e38a046f534dc579e38d0c098bc3ce6cc8185bcb9ee20435149a2f598b2940ddb9962f56a29a03415602213f4de2f315d31b444a4e9ab2909bcaea1b5152047e1c2c1a3abffe63d2f4039a307b8b6c5ed2e96e0853c55d3315d496f4880b39c4c5749567d30b9b4a22eba5d52c5ee5cb468406589ee05f022a7f6d17b8c597f3e0860916262aa8b88b57714cb17aa131b87af66f50f8aa891798af7751aa9f55ce2f32dd17d141f119c67d0e099b0cf8acaee70ad29d164d22f315d883ed53bd4867355febe6eb55cb6841c3a3634534dcd2ccc36717d1a694d0cf6abd4c681317879ee3f239b4e557d84e8f48d9f264c6f69ad0ca69c1cd96b58791046accac74eece695501f3580f58406734c50ca52236e9575549dd61d1cd0715d44b2ce6031021a0e6bb0b78461ae21957457f622cc1a717ba6433b1bd29bc829a2e6bad192d8456ad51e1869a1f52b56af611af5b79c13407cba1b35650bbefa73c5dfd4c20d8a35650ba9c4ef2ccc16faf8d7175d493ee4e69c5ab9b9d4cca7bf176f13046c5657bc98d0c96c23456a95ed3cb17b2d0b16add884)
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
    0x767f1d2458bdcd77369f4ee00a3b6065bd8fa14e1c50082bdcd3c5e455b39832a66bb2857b82d7db67076e625c42973319570ee78691a816acad779f46abda1162f53e5b670e4d98e1c502f695db63c88af72a7387b90f63328d7942eb8b4ce1162b53f5b2d12f960f354a1a2b02862f6ae4e0f3a30130b879bdade0c2e3abb90377075a375f419c7081d29e79c20b4e97e9984c2e1e1b4cc8aa830b567750623a419da14b8f8ce04c4e1e7e8a7830b8eaafab185f042e5ea172cae949e8f6a8205a753d5b30989c3c1c86c61e6ab6855483c6eb9bb82f03a93eb16ace193b9ce704)
    (by decide +kernel)

end CompactNopert231

end
