module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 76 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_327 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22528, 22536, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1720f0fa7aa40d2c3aaf6f18f0c5647882eadce3d624d8b7442eccf17d13a7904177611d5c6687039fdbdada59913c8177a442a9bb18fb3369751b9ca1436c2f209d3b08eae334381cfeded6d2cc89e40bab771f621b0dd216cce31454bc820ba7818a3704ccb1a5154bae7553505e413bd242ab7663f99a97237728a1a82f209d241e902a6ed8fcd297471ca50e42f209de902a6ed8fcd297471ca50e42f209d5bb8fb10d86e90b66718a2a5e4105d1b08eae334381cfeded6d2cc89e40ba4adce3b620d7b7442cccb18d14a790417485bb8fb10d86e90b66718a2a5e4105de0828dc1332c674552e39d54d417904e9c881681c2cfbd8d0621135520630be11e20bb884cfba75b0ee985b99a3122a88f105dd863a9c6343c0b3f93fba5585417904e95dcac9b6e859e3a2cf2082ee21a3aadbbb0b9d1c8b91e20ba4f960036a8338a99353764e9247882ef960036a8338a99353764e9247882e9f2c006d506715326a6ec9d248f105df2c006d506715326a6ec9d248f105d24803a0cd20bc6abd303068834f671c49a71da6a930b23c41762)
    (by decide +kernel)

theorem part_0_0_328 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20024, 20032, 22528, 22536, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xe18762326246b8e7e82f72bc04dec20c5cd65ced05ee57110bcde90c484730695ca90bdcae774960de86a7dd6673cfbc8e4653b02f209d3848cfb8f6df63261a8c8ea6e684f205de902a6ed8fcd297471ca50e42f209de90155bb31fccf4bd1c39450f417904e9d8475719a1c0e7f6f6b696644f205d5bb8fb10d86e90b66718a2a5e4105d248e833482f1aad60029650939151a47bab8388a19585e413b00)
    (by decide +kernel)

theorem part_0_0_329 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22536, 22544, 16384, 16386, 16382, 16384, 16382, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1fcc9a482d90cadc1505ee57275d9fb39dea5ba2d111d8ac002c2f209d5817686d6c5f66d01eb190b97fa56e3c820bab07b45ad2fada0f5b21cc14b29e4105df260006d3614d3fa9541f7154c9b0bc82748527f4bd876660846075aaaa5e4105d8a90f6bdd38a0cd68374b0cb4c351cc7904177c98001b4d8534fea5507dc55326c2f209d614d3ea9441d7154c96a7bad9cfb79041741527f4bd875660846075aaaa5e4105d8581eb4aaa6c5ae1996997ae7953c820bad0)
    (by decide +kernel)

theorem part_0_0_330 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16386, 16388, 16382, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xd654bd2c6af2055)
    (by decide +kernel)

theorem part_0_0_331 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22560, 16384, 16388, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x2d85210eaaabb5946154779be520fd817b44eecd317346bb1338144ba93ccb1840022b613350bb9c52585ed50c56d350fe14f13e9073db19c332d7882eb1ce6dd322b53dfbdab60db34d65bc820ba40)
    (by decide +kernel)

theorem part_0_0_332 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20024, 22544, 22560, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1d9b4a816dcb09a8557b1b59acb163d97c3436935f227ab8f2082e8)
    (by decide +kernel)

end CompactNopert231

end
