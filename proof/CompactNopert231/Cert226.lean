module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 226 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨24576, 32768, 8192, 16384, 8192, 16384, 24576, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x5dc42fb5ecd68289e099d815af39441b7f99c269ca94a99b8d6850ac552017fbcc03749c80435e710658c8df095ee33a718811a2546f4f0233d80c57b48196034282cd06fdfc3f2b14b8d486178a5b402a54e80615730087b4e5208394002f034282ce2674dd8e5836bce4741ef320cae3aa1ba5d365a56025e5a0345560251d601daf398a1b5decab5a1b5411a7105d3a028acdebefde80c46acee9c58805d0635df1f8ec03cc848051a87008bbd2010d79ca41075c5e1ff42ec7a34a20bb0a7cdf9c336a8235670bae0bd5dc195c7526ef8dd82029e9602a6b78ec99601dee31492834482ce04c482c9d57633346acaaa06149c14bbec980bd40208f695d44d067bf3030ae8156a409ee20335e520836c09880591436614d8d4808d8c80a26e8076bca20cb026241671071e618c99d2b6aa69d56bd620caacee949fd7b17ab182d5a9d6d6d36dbae053609d9ab105d6ebd082d5aad46cc7687b0be0ada815af588324379c84)
    (by decide +kernel)

theorem part_2_2_32 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_33 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_2_34 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1c6e0ecc577f6a32ac2e8fc777c5250cb3c6721c7ada2858bd5936c2aca4af5a05a65018b17a5d93facb677202251180429ab808545e576188d1c098b059394bdbed06e934e2342866f4966922359b333d88f48569d3e0af4e92f399e2ed4d3ca59c5e9955a7ba6876f5dc50c5e97c6cf8ed66621acd31795f04ba18607687af6b350bdc97437b1deefd2e2fdb76c19bd4ebe224fc743f9c9419d3dddf297bd6e9ef03dac587059c5ee50770023391a3d7adb4addd09be617b66670dd84457a3464af72921b5c3e3aa6a20ae0a600209615db128ca7a9e7e1e978f14ac317b945bc1077984c702c8af5c59d4548aac71cb799949338ad12d904c682ca00de7ecae053456ac5d1b188fd107368915982ecce9cdb791aaa83159f58b965754af422c5eac05c8262c1651ee61ceeecdd22a25fbd4ea0de2f5a8b3422567b28c07e387d877800b31b0d800e0345a845b8bd6a2cd2335d984c682c84)
    (by decide +kernel)

theorem part_2_2_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3f7fc9f07bf0915a50ee672fa20915a951dbf0f56d0715a0cecc0bd809d83a5996fc977679278bd6924b4d30537ef4b5244ce8b17ad25963cb1820825cd68617b158ad262cb1b77965444ce2aabee7fb41658bd4a8236c5deb841131785d0113551330698bd6ec7a2909338ad02641f62522ce2ab7ceae8dc261a4bcb056d5c03967171e596cce144e5561ae58af5a39c4aac95f249033b6b996711bc2ec611394404bce6aacaab9c4af80b673d5e3176a45275a394e0d6d08b13ad337c03a9d54c0a591968b634884)
    (by decide +kernel)

end CompactNopert231

end
