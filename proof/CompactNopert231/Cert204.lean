module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 204 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_199 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130b8798e6120a86ab623e4f741aa4303a6138387295d8839282d7b365ac1db9a092b86eba055486104a562b875e0bb2e09e261c12525d2d39c7afbc5261313e2d615e3a3aa4f18656c9aa8aa8350c207640ec8bc88f485541e9ab5786e68143348dd0e515626f5055901a6d79160478665a4a185d8a7288a100a1ab1f94468eee3243adf92b72055529e20ba8a7f3a548f0959430aab635131226a9242eaec42a2fd43d0327a1d2eb1ac968db168b87014f4d00ea9246095cc860d5ce5baca120b4d2f5d80ca92d2305a63890b2c3688aec8a654921760fd69927c10835242ec45a0985c3c2c5cf71617a4d2c5e92ba9c800fd2264f563457f13a15c56e32cfbc9ea4ba9edc40e84edf5b8f33dd2596d552fd2993d6395353a2e0b111d3ea98a86d7031970751cd724aa644f2a0c81d11c62675811c94395f31592b622728a4a1b4f7237255f56a750ce49762a56e3b30a0f623861bd21759ff560c2b4aad949f8f4742f9ea11526e7a6ca5980175a88a694c9eb186d313)
    (by decide +kernel)

theorem part_2_0_200 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_201 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x13cc2ce99f71256326710b3ead59ef8758d338a3dcd9971d44998556393ac3acf8074ca2ab6a78159705e655531185d8934bcdfcda6dce7149432acdf23e2b9c6692bad271ed4d338ab1270fa225cd33885d545fb22cbf6ea5a06f74ce2575a33f0dcd0765b2a09c52ec4e003db44ae01a4e30b3f07d4aee2946c8456ab888a969c6196765dd9481f9ee3a1b542d49c7284d47a6c638a5585708cc11230aa9bcb6ac3cb18e290b5f0db8a8b63375968349c2d755f49cd9eed4efcbcde2c16a46e995e6491855684)
    (by decide +kernel)

theorem part_2_0_202 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x260f0f3e765d616d0112f185d4f2191c06f48557e210cd2abedc101f037340a26a46eb5b88a69559718866d562c9c809e80ab214fb96c40bd2ac8356b56f562401e4b580410d0a380bdaa4cad141307879c6456cc5ff4f498e49c317a5d7ca9584dff4a29e90b3f04657878bf8c30cd6967b0f9c4d9dda08729a40cd49753833b3f24f48c2ebb57516985e954b3e4890414d2aede8cd2255c3e8cd21562c6ba4185ed553ec020bd2ab88a0985c3c696b386a26614bb1b4b60c419a92fab8e77d20c2f4a5fed9c473b055ab0619a92ea61e5283a779f90898ac2d355f436e04b505597f2e604b7b02ea75ea2786470a8142f629d69d6e9853a0fb00a9c7e94f383bee02b5247130019a482280e96b8676a3a542d524f2a65ddd09341040ad29feb60987c3db96dd7aab404524616f9f8c9bd739c1856a5631ef6a199e3a350b56a75444c3c39c185ed53add51f840b247a150bd4975a244)
    (by decide +kernel)

theorem part_2_0_203 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
