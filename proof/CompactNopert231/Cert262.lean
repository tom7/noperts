module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 262 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_24 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe3be0566902137b4e164f571ebb05ca49456b3c0e72edcdc53415a77330a4d49a5813160b25f5dc35ccf5a2a4913af4ca10e495a02e4131a0b20b3f16e2b7e873e2f33d524ca64b33ad657e663158492d2674afae2519a4954be58cb1a6235632f93d3a843925557c5d9f78999321ad0b4bc84)
    (by decide +kernel)

theorem part_2_3_25 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 0, 8192, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xbd3f2b8397340c94566558c9de2f376eeaed69830e99382ccf86f309830597370c621a2f1a8aa05ee496509850596151b4c4c054bdab45389c92b50ea7409074135234a2544cc651134e61bb3e14d0e88cb6cf174c5481a4928c52b8d0d41b4a3550989d34d3e1ab7c0106b89579d31ad69219b525884d2eebae713842734ae84c202ca3585a534952066d7a3b0d98d5041c9a56854fa373d1e4ccfd2387cf1a8a970041ce057a9c3c088c966e6a4358000dc97b1aae6ccb03ab64913b9cc0ab82b6b44b8a37504c302ca6d0364d99530131b42f41b4a34c0ae8dcb809f8fd37c4cb03aa65113b7b4cc2eea6968c4ec3965399a28da955aad91a334c468c6f1962154c3c760122d49d986bbe645313a332d9355d887af9a706c7b69836e6c6b775a74ca2730adba15a25fb51b52adb1d04988d572d7f38e438a5298a32da37c8f14a535745cc45149d295be4c4613080b2)
    (by decide +kernel)

theorem part_2_3_26 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 8192, 16384, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x15e4d31541fe76051527943284c282c922bc227595a50abfba8f25215c14a75b18eb993d6e97281fb103005b2a327019394592328ccecef5f1aac2f8a8a4d3390d753a50355c6c9cbf16139a574c1f8e90666689503050597932a79c52657a549e8d2d3aae762b25989a654ef9b596641a8d3984ef74e9ade876a558ddcd6b5aac0caa1d31e2d4bb04a78bb837134bdc16a75b04c282caf786d505b8e859b82d4df19d53bd9ad036fb2dc8f295cd1065b677144457344ea09850594e5865c313929401f514c25af03b3baad8944d4b11a38a282da1c81aed433725dc7fbe4c0cdc205cd2bb2d685d902cb6819b4aed290daa0d78d0b3685c826c1ae756c671b6e72a18edc958e63ec364628a5bae723c428b52ebb6790c39352a4b9f7d388a29526ae6a04c482cb561790d2d1290c7d6d9072bd201ee28a2d3392da7461970989ddf20179ef0de1f5c9d1eda9db239862b71b0e02e98601b55c78d5c471d3168c52b9e67f49a51d58147169dd8ce2c4b23f6b3032ec0bc4baa65169c754839cb7a7af146c0c8988c4efce8a6234a02e4d4f96105d5046ea4bb7329c3d66cd924e615bfc52a60931389d7f3ae65d9dd14935277212fbbea03ac1d268754c46275ab5a1859e31a21e2d4bb1e9a09a682a3ea51ca2972148cbfe3961d2ccf16a5dac2293a90264c46130e0b2)
    (by decide +kernel)

theorem part_2_3_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_3_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
