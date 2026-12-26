module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 236 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_71 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x293a3d31b8aa84eb62708369158130b879a9ea2a2aae31a8a59b4ee8c89bce9f99dcd2bb33bdda8c66db20569ca37627fa64c64fe93ca59b4eeb1b20bb8862bc0a59b4ee963c25871a79730771c895ef5734dcd2cadacf0f4ca659b4ee94689b587c9964234e5742d25916444ea8e0315a733aa28e16a249370f288177b658e88041dcd20a5fc5e94bbf4cc01a2c1bc38d9b3a869ca404ab377b9fad2e08d3904e8bcbb519da05548d31d8d358154886c512db4015fd6f004966d30e4fb3b304c4e1e7c8f9286d28d4e7a301c4e1e71ab45d908b7893698aebdb8411966d562faaeb38762bc0a59b4ce75119fd84d606b9de5c181ca18c791f473ecc64a0092ce2e69ad6d1606c5422e12cf12bbce1c966e3b8e68bc52efeb5435dd9f19c39916c6576934089782ecd38b892be88b334a666a7603a98215cd33aeabd2d26d5042cda671d5b17297127644b5ace600867d54d3839a5b5b58dc7d20cb3699d2a3176ac8ad3aa32bdaf4f06469cae936a02c3380d99ef63b4c475c77edd2502b4e5556765404ebf5c662bc037b1513b4e51025cc8b6876a369ca0754710)
    (by decide +kernel)

theorem part_2_2_72 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 16384, 24576, 24576, 32768, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x15c4b15843c50aa8361597cc3ac6067038e2d2bb026170f32447fadd1113ab9cd749ca2b395d19177ab9b35c50774b6715d064471aa34ce052ce281cadecd0ccb8669c50ea6d432ccd5d69188c072a3eb4cf8045df0e782ce261ca63e558cffa843b694c4e5c010ab498842f0b4013199cc51dad1d8478aecf82a8e6ce6dddeebdc01259c5c7958e366bdca2baca1316713b5e1c62aee0bb1b552cc2966e3baf826599a54710f8d7326878a15582df4412483aa426270f3f4c4c45a2fa63e2403c6651b9dd7593b3bcb34524d0fbed02967168e56696e58e937a16711b9d5c669385af2cb29d828e2d2b8c5463204c4e1e6cb7ece94da4cdcc14902f524eb94505942e5573dc40d6a603162b33ba18cb629eeee4f06e5b80d15a0c394c0bb02cc000d9b56bcdece272ee1d2bf00a37d58b46c67259657384e08cdeafba05898a37576e6289a0c6ef185e6102a5480c59c5a61db2a5381fd0cf66cfbb46662bb450e52dc1131cac6662bb1bae60721aa5a7dbe02199b31e33398b2cb363b4366c10b389dd6cdb16e3e19042ce2773dae6bd9dbead6e9b5f5107e43e1d00b3b5a25059c5cb3d9e2b59c8ce94cd135a2e5ad25a47de235db415601cb38b8d2c510)
    (by decide +kernel)

theorem part_2_2_73 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 24576, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_2_74 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
