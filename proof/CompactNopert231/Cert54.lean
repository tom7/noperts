module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 54 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_213 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22272, 22336, 16384, 16400, 16368, 16384, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x58eece26f4c81102c8d9169217904ee2ee7f0ef04b3163cd23c47227902ee7074e301a85ed56ee0341c99c95c2f6ab5ac017abaad99d3217b5503730755c952f5d015d1b82c4a60ec8f105d6075baacd76f11966718a2a5e4105d2dadcd48dcf38ab299e4105d836a4b7c25dcaa26f5765d047882eb5a8e1e8ed371af12d16e27902ee309cc475f38eef485ee554cfe9af105a99f8b8d6ef8cac36de4105d1de82ab7f6599128ea0871a9ea82f209d0a6bf3f7802becf85c0b6fc796256f2082ee4433eeb5bbd76970e3a9b499a13c81741e833482f1aaf4c0d02225385c6d2c1c52a0e4f6c8f105d88e738753bccc621b100385e413b1357b792a2b3c8157bb0a9bf419c74f9aabae74923c417534e3910bc72cb35367904175f7a0aadfd96644a3a821c6a7aa0bc8274e771683a536ad98cc9384d50ca5d89e40ba153a29c5984318752a5de4105d8ac7957089cca104b9f015ecbc820bad3a50c82cf55a3bc81579b0519c599fb07e81d165cb14cac2f209ddea3a9caa5073cad9b5d96991447882e9da9964ad5b3ca1c35494c09e40bb36947cdadcd6f626309e40bad10c3e955114ec90b4d1dfb3e4bc820bacde29441bcd213cd95ab34cbc820ba1b5b9a91b9e7156533c820ba275d160f6d9fe0fa06821c1246a0bc8275a)
    (by decide +kernel)

theorem part_0_0_214 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22336, 22400, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x14e63aea160ed68963d87e104e82f689dd305ea0027a734a41c2d4f94b447882e8)
    (by decide +kernel)

theorem part_0_0_215 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20096, 22336, 22400, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x29acace2cbc9a68f27f703603509ed0bab46e94b93ecd102cc63745cbc820babdd4d20b8d0263430540879041748)
    (by decide +kernel)

theorem part_0_0_216 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20032, 20064, 22336, 22400, 16384, 16392, 16376, 16384, 16376, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xa9678eba57b38d28675f36fc3a3b0bc8276c43c0c58f4e3e43d7bb17e17d09e40bab2fd2b67a552d86782c51a114f56f2082ef1e0a3386a4339929f366da34ced91e20ba3a0cd20bc6ab57eae89601186caccf2082ec5a5dc7fa576734a33bc494714284f205d5cf81af4c46dd0664f29a4a5e4105df72001b8314d0b4f8f5b854b7417904e9f415eb2cd49ade9ec27902eb4626bf6f254567902aab1bc8970621fb52cd6cbf2d88d5cf1e4105d4b2f4f681def038ec369b524bc820bafde60006e2314f4114f03cfb8512d5817904e90b7d2cdcc2d22ab47013f879041767f8003d06db6c7c34381d01247882eb554785d1ed1b86af9be7480bc82759d3870a13a3cdcc2a756c8da8e68b8f2082ee6ae2f5286312003c727c4f247882ef288a3388a3939829cb635ac4d2d91e20ba866f9683a42a13afaee38754a4a2d91e20bbdd854dfa0ce3a7cd55d73a491e20ba0e0090464dfd2b1a2d8eaabf217904ec6564e909478b79a57c9ec3c820bad1)
    (by decide +kernel)

end CompactNopert231

end
