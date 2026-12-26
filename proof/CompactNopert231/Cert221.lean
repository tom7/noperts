module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 221 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_15 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2b1936bbf21036ed4ab8b4e188266b1a6912a4b72fe3ba63c54968088c13080b26bdca1b17e1b0c302b3584d16ad27884feb31d0669d95c125149da0e3e71cf74eb31c9159d3056304c302c8d368f699c364c4e9855182618164e6051365a56013ba5f9c315a5b12539cda2dd0daa089944ed801f38e5cb807bfe145274615b2a1c7a24af890728a59996c13060b265e6ef39b6b149d2875398abb34841c5298b5f396272487ae49148d5596db631b528cd5caf662cf79162732b571d6ccfa714946eb472fc831b4aaa88d0ce8c9a698b46e80c282c95911577839cdb9a88d46d624b2b9666ae72eff159629395d65d4f362bebf95d82658b4e51ca95cf6dcc6d2aaa05278f54b9042267233ae5e69b85322e0db417b921a516a4b6bb3925d3d809ddc46f521b1a516965605060b28e6d0ab821671554de2d0c0364869c5aec6f1d228d96c64ff97ad52cdace4d49876b952bc0ca43619a7168e570ab4ea28f139a372d6e38b4ceae1a931856bd0d38b5d704613080b2)
    (by decide +kernel)

theorem part_2_2_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5b3f09e2d5b525704c282cb65dd28a4e94c5c130a0b26cb9144678a52906c717cb06989d280b82614164e1463cad5419e2d5b9367c52e95a6af27b413f013f3d00e78b566925637a04c482c82dad70a43c52a96cfc278b52e445c82624164d827bedde3055d9730a4d4bac175fceae05ab3019b2399d0989059381da8f58c714a53a7caa71aa746c9ce348dae69352e84c282c831e6ad6f3921c6d42aedbca02da835b4d96ed60c38b52894c6e8c32e5ad11ab162ad656100e38b5279200179d6bb5cdb232a13120b24796c731b52ac62168b0c62b6583d5b50574bca38b1272da030a0b2172cb7fe731c52577fcd6289469485c9cc9b0722d81cf43768a4e574561da8cb11aa91e606b1166d1baa2fb7d818d89540165f5872596ba656ef961cb736201c71624e5b61fc4ab4645c031195db96291bac9897cd6814b13292ae7124950768588d480e344edc4a7ce58de6103b7480d19b4e5959f1a18cb36aaa0759b694de07323f3791669d9774a00934e516cacb8ce8669b154e2b3d3a3f4e83b66a2fd00408fd3e326945a595cca7a8dde9e8d91cce92b41c5ecb968eb3698aeb8c382b0f4c669b4aeb8d6099166d552a1ec926ab3832a69b52eb594a459c556994259b555f3bbdce5d2b34c35218f9cb3763ac8db3315d7046130e0b2)
    (by decide +kernel)

theorem part_2_2_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
