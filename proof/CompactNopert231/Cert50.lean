module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 50 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_188 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22272, 22528, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x23bf77e3895e40ab8885e6ee235bfe8ba74f3c783b7cc5c61589e40bba5a73773a3a1620182f209d2ce74a6f38d634abc820ba23)
    (by decide +kernel)

theorem part_0_0_189 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22016, 22528, 16448, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x873cf9c91e40ab8885e6dabdd5d9ac8033ff5ff6f488fbc3dde8b1fe87de09ed2065a854de9a350bc8a966ea255d7db23c830ba23)
    (by decide +kernel)

theorem part_0_0_190 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16384, 16448, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x41200fe8f47b54f391c461ed105d)
    (by decide +kernel)

theorem part_0_0_191 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6db2544d3606b0047f72ebf7915cd0cbaf901eebe4d9b56171ed208328)
    (by decide +kernel)

theorem part_0_0_192 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1f38afb647902ae8c84d3611a1ccc2f6ab48ea3f244a1791565dc78a333436f5499660c6fa2fb7904177d60d9c868b019f8e870d3990bc827437d7cba3b71f3855cabbc820bb19d2a25a358d6a57904175a838a8269b132bf66f2055da852dd6b75af92ed263a259f417904ea058f429c818849972691de4105d900af5ac5b00b153fc8d1f7df3e16f6882eb5a32134dc442f36c10c2f370088792c9decb72d2649047882eae2925d687732b9ad719c411e20ba5caf527882ab5071504d3602273577e38542f22adb6963e3312d255d18576e947218d3e258d8d959697f33f1ef20c4197ae34741f9c8a669dea79047882e9659e9926c8186baacf2082ee31fbcba5148aabbb1b85e413a4713331bd998dec4c613c817631d55443434b7a5a67904175ab0430bcdd30ce77934755776eabf97a48f105d61b6b03665d5f9b8cf2082e8e26e738af2d03636c17904ec21c558dab57882ab44439989a6e32448b9d2492a3926b85e413a2405d7fc4fc39bb2577f97225981bf7279c63bd9a4697ef3da410656ac10c2f37464269ba32134d66b17a254a8eb612f2e01965e4105d1071504d348b0430bcd6466a981c689b165d5b4c3c820bbecad26f6a699684d82f209d9b4b9b8a209e155af51b766fae9666c6a3713c81748cc479673a4924f704670bc8276355ecf0a3419ae70d83bc820bad1)
    (by decide +kernel)

theorem part_0_0_193 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16448, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10e6db66f6855)
    (by decide +kernel)

theorem part_0_0_194 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22528, 16384, 16448, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x16e15b3286aadd0c937eac72be84f685d)
    (by decide +kernel)

theorem part_0_0_195 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22528, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x193a6169b80e6479bf756177209a856068fe67eab516ee93ab3c3b6ecf4cd8cb58cd2f1ed20832e841f93b4e47389e455062ad70973fb81d01de33ed76d4f6904ec780e6479afe1beccee9ad05cf4d984256346a692ad53cbed919af6904195db7857c5af97b20616406a6174fa965ed20832cb8de5d41e7912217b63486a44f205d4c8)
    (by decide +kernel)

theorem part_0_0_196 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22272, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6d0b6b00d87d02f689d72bd49e20aaff67f43ea5b3369099d9ea1c189586aadd2272d8f69041960)
    (by decide +kernel)

theorem part_0_0_197 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22272, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x71ec7564826915d09323cdc5cd03188e9c22aa3a53255e9ce951e742f209d769c8e3b610077904aa6c7ce534a6cc1eb3f0b41879041748)
    (by decide +kernel)

end CompactNopert231

end
