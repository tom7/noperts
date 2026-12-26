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

theorem part_2_0_200 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨28672, 32768, 16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x130b879e51363ba0d32185d6c47c9ee835486074c27070e52bb1072505af66cb583b73412570dd740aa90c2094ac570ebc1765c13c4c3824a4ba5a738f5f78a4c2627c5ac2bc747549e30cad935515506a1840ec81d917911e90aa83d356af0dcd0286691ba1ca2ac4dea0ab2034daf22c08f0ccb49430bb14e511420143563a453ab7f42a0d20d58561ea185d453f9d2a4784aca18555b1a89891354921757621517ea1e8193d0e9758d64b46d8b45c380a7a68075492304ae64306ae72dd650905a697aec0654969182d31c485961b445764532a490bb07eb4c93e0841a9217622d04c2e1e3d8ca8e32d9a164f4ba9c800fd2264f563457f13a15c56e32cfbc9ea4ba9edc40e84edf5b8f33dd2596d552fd2993d6395353a2e0b111d3ea98a86d7031970751cd724aa644f2a0c81d11c62675811c94395f31592b622728a4a1b4f7237255f56a750ce49762a56e3b30a0f623861bd21759ff560c2b4aad949f8f4742f9ea11526e7a6ca5980175a88a694c9eb186d313)
    (by decide +kernel)

theorem part_2_0_201 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c3e1e)
    (by decide +kernel)

theorem part_2_0_202 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x13cc2ce99f71256326710b3ead59dc7324ce28f75ccb8ea24cc2ab1c9d61d67c03a65155b53c0acb82f32aa988c2ec49a5e6fe6d36e738a4a195ca3da8e2b4aad271ed4d338ab0a787de654d33895d545fb22cbf6ea5a06f74ce2575a33f0dcd0765b2a09c52ec4e003db44ae01a4e30b3f07d4aee2946c8456ab888a969c6196765dd9481f9ee3a1b542d49c7284d47a6c638a5585708cc11230aa9bcb6ac3cb18e290b5f0db8a8b63375968349c2d755f49cd9eed4efcbcde2c16a46e999f6491855684)
    (by decide +kernel)

theorem part_2_0_203 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 16384, 24576, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c1e1e7cecbac2da0225e30ba9cbb039274903802786be9c71e4180242f52472bc5f42c985e955f6e080f81b9a051352374bd84334aacb8c4336ab3272027a02ac97c7082f6ab141ab5ab7ab1200f25ac02086851c05ed52656520983c3ce322b662ffa7a4c724e18bd2ebe54ac26ffa514f4859f8232bc3c5fc61866b4b3d87ce26ceed04394d2066a4ba9c19d9f927a46175daba8b4c2f4aa59f244820a69571f46690aae1f46690ab1635d20c2f6aa9f60105e955c4504c2e1e34b59c351330a5d8da5b0620cd497d5cbc54f50faa19a52e2d39c473b055ab0619a92ea61e5283a779f90898ac2d355f436e04b505597f2e604b7b02ea75ea2786470a8142f629d69d6e9853a0fb00a9c7e94f383bee02b5247130019a482280e96b8676a3a542d524f2a65ddd09341040ad29feb60987c3db96dd7aab404524616f9f8c9bd739c1856a5631ef6a199e3a350b56a75444c3c39c185ed53add51f840b247a150bd4975a244)
    (by decide +kernel)

theorem part_2_0_204 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 24576, 32768, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c261e)
    (by decide +kernel)

end CompactNopert231

end
