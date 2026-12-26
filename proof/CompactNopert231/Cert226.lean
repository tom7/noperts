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
    0x2ee217daf66b4144f04cec0ad79ca20dbfcce134e54a54cdc6b428562a900bfde601ba4e4021af38832c646f84af719d38c408d12a37a78119ec062bda40cb01a14166837efe1f958a5c6a430bc52da0152a74030ab98043da729041ca001781c14167133a6ec72c1b5e723a0f79906571d50dd2e9b2d2b012f2d01a2ab0128eb00ed79cc50daef655ad0daa08d3882e9d014566f5f7ef4062356774e2c402e831aef8fc7601e6424028d438045de90086bce52083ae2f0ffa1763d1a5105d853e6fce19b5411ab385d73dd86d0a4718aa4e5184ed44a00afaeefe00249f063d5378535a002dee314924fd7981c241671d57633346acaaa06149c14bbec980bd40208f695d44d067bf3030ae8156a409ee20335e520836c09880591436614d8d4808d8c80a26e8076bca20cb026241671071e658c99ceb6aa69e56bd620caacee949fd7b17ab182d5a9d6d6d36dbae053609d9ab105d6ebd082d5aad46cc7687b0be0ada815af588324379c84)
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
    0x1c6e0ecc577f6a32ac2e8fc777c5250cb3c6721c7ada2858bd5936c2aca4af5a05a65018b17a5d93facb677202251180429ab808545e576188d1c098b059394bdbed06e934e2342866f4966922359b333d88f48569d3e0af4e92f399e2ed4d3ca59c5e9955a7ba6876f5dc50c5e97c6cf8ed66621acd31795f04ba18607687af6b350bdc97437b1deefd2e2fdb76c19bd4ebe224fc743f9c9419d3dddf297bd6e9ef03dac587059c5ee50770023391a3d7adb4addd09be617b66670dd84457a3464af72921b5c3e3aa6a20ae0a600209615db128ca7a9e7e1e978f14ac317b945bc1077984c702c8af5c59d4548aac71cb799949338ad12d904c682ca00de7ecae053456ac5d1b188fd107368915982ecce9cdb791aaa83159f58b965754bd327c4aac05c8262c1651ee61ceeecdd22a25fbd4ea0de2f5a8b3422567b28c07e387d877800b31b0d800e0345a845b8bd6a2cd2335d984c682c84)
    (by decide +kernel)

theorem part_2_2_35 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1fbfe4f83df848ad28751ce662a70d317add16b6e2f851af48ad2676605ec049567654325ebdaec8bc5eb4965a69829bf7a5a92267458bd692cb1e58c10412e6b430bd8ac56931658dbbcb2a22671555f73fda0b2c5ea5411b62ef5c20898bc2e8089aa899834c5eb763d3a8519a5685320fb129167155be75746e130d25e582b6ae01cb38b8f2c325b08b13ab0d72c57ad1ce25564af924819db5ccb388de1763089ca2025e73556555ce257c05b39b6670a2b4ad0d75ef0eaf0923957016339884)
    (by decide +kernel)

end CompactNopert231

end
