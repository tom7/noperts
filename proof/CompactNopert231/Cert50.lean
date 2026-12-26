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

theorem part_0_0_186 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19712, 19968, 22272, 22528, 16416, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x23bf77e3895e40ab8885e6ee235bfe8ba74f3c783b7cc5c61589e40bba5a73773a3a1620182f209d2ce74a6f38d634abc820ba23)
    (by decide +kernel)

theorem part_0_0_187 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19456, 19968, 22016, 22528, 16448, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x873cf9c91e40ab8885e6dabdd5d9ac8033ff5ff6f488fbc3dde8b1fe87de09ed2065a854de9a350bc8a966ea255d7db23c830ba23)
    (by decide +kernel)

theorem part_0_0_188 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16384, 16448, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x41200fe8f47b54f391c461ed105d)
    (by decide +kernel)

theorem part_0_0_189 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6db2544d3606b0047f72ebf7915cd0cbaf901eebe4d9b56171ed208328)
    (by decide +kernel)

theorem part_0_0_190 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 21760, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x582185e6e8c84d37464269acd62f44a951d6c25e5c032cbc820ba20e2a09a6916086179ac8cd53038d1362cbab6987904177d95a4ded4d32d09b05e413b36973714413c2ab5ea36ecdf5d2ccd8d46e27902e91988f2ce749249ee08ce17904ec6abd9e1468335ce1b077904175a)
    (by decide +kernel)

theorem part_0_0_191 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21760, 22016, 16384, 16448, 16320, 16384, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf9c57db23c8157464269b08d0e6617b55a4751f92250bc8ae60d4ed70d5a54e1aa4a604f205d638cdda652d56dd44b63acd7a62b7904174b7d7cba3b71f3855cabbc820bb38b0fb740d82dacd7456e6558d05e413b8ba780ef4e414c925ae394dd265627902e92ce9512d1ac6b52bc820bad41c54134d8995fb37902aed4296eb5bad7c976931d12cfa0bc827502c7a14e40c424cb9348ef2082ec8057ad62d8058a9fe468fbef9f0b7b44175ad1909a6e22179b6086179b80443c964ef65b969324823c417541a04134dec1a71628bc245a633723c4174172bd49e20aad41c54134d8089cd5df8e150bc8ab6da58f8cc4b49574615dba51c8634f8963636565a5fccfc7bc831065eb8d1d07e72299a77a9e411e20ba5967a649b2061aeab3c820bb8c7ef2e94522aaeec6e17904e91c4ccc6f66637b13184f205d8c755510d0d2de9699e4105d6ac10c2f374c339de4d1d55ddbaafe5e923c417586dac0d99757e6e33c820ba389b9ce2bcb40d8db05e413b08715636ad5e20aad110e66269b8c9122e74924a8e49ae17904e890175ff13f0e6ec95dfe5c896606fdc9e718ef6691a5fbcf6904195a)
    (by decide +kernel)

theorem part_0_0_192 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 21504, 22016, 16448, 16512, 16256, 16384, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x10e6db66f6855)
    (by decide +kernel)

theorem part_0_0_193 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22528, 16384, 16512, 16256, 16320, 16256, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5dbe6de88d7855b70ad9943556e8649bf56395f427b42ea)
    (by decide +kernel)

theorem part_0_0_194 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22528, 16384, 16448, 16320, 16384, 16256, 16320⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x193a6169b80e6479bf756177209a856068fe67eab516ee93ab3c3b6ecf4cd8cb58cd2f1ed20832e841f93b4e47389e455062ad70973fb81d01de33ed76d4f6904ec780e6479afe1beccee9ad05cf4d984256346a692ad53cbed919af6904195db7857c5af97b20616406a6174fa965ed20832cb8de5d41e7912217b63486a44f205d4c8)
    (by decide +kernel)

theorem part_0_0_195 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22272, 16384, 16416, 16320, 16352, 16320, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x6d0b6b00d87d02f689d72bd49e20aaff67f43ea5b3369099d9ea1c189586aadd2272d8f69041960)
    (by decide +kernel)

theorem part_0_0_196 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20224, 22016, 22272, 16384, 16416, 16352, 16384, 16320, 16352⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x71ec7564826915d09323cdc5cd03188e9c22aa3a53255e9ce951e742f209d769c8e3b610077904aa6c7ce534a6cc1eb3f0b41879041748)
    (by decide +kernel)

end CompactNopert231

end
