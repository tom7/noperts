module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 277 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_83 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 24576, 32768, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xecd61173d359f7164e2c55668ea8a461962497117bc3648c2aa35dddcd2bcbf43aa9a30bb58d0d2d64ec40bd8b75bdb3653fa7549c28ccf1b15de94e0b123334669b538d7ad355134eb26230baf9c3a148aaf0450c2074c38bc4699730b1637651938b040bd4add4f3471563d02f62dd71b868217b350293a53dc6c5772830ad49485f3df3a3a0d04102d5a9a93739b41dc58465cce1c815246ee896ad2eb470b85e956529be417a558bb82f4855d9deb8d5992a35e90baccefa29a429035d184c202c8bbc630869c8a1855f4845f30bd2ab5f81ae70cb4e77a42aae3576548f405396be5c8e91c619a558c261c1644892acd46e3d552f2f514ad7ac419493fae6edcc2d389d06d79533b42ab3a3eca990ed0aa24d666f29531da155a793b19c223561461fab27945bb86a336bc4175c672c04d59d5fe718bb51a712b3563f94dab3aadeaa8cef37b1ba139cc8e63c9103772d79c4196270cec838a6c0ab5614a0beb31a76b3ca9b5e70b53b7cd07ad77586b596689433689df0213ac7f25bca55976504f740b3669288350011a16d1193b2d5732a64694620cac89fcf9806d99c4ccfd1946aec6b13771c9b6bc514eb9395ed18a56c260c164e28e2ed683cdd658309de02cded60836df2fc03cad403036f63866f6b5133bc8f2cc2d07496934942ecaba1ee2d1a312b55b806fb669414da56a2f8c984c282c84613080b2)
    (by decide +kernel)

theorem part_2_3_84 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_3_85 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨16384, 24576, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x176fc60678b55b66708f16ab03ce8b6a2596dd68c49c2ee2edab61d009b7521e2c486539c2eca5dd9043c5897553c394356985aa3bb5ea39ceae03314c976944c78b14294d5a4e2f3080ae2d65d825bb8e9193162c61b538f7b37696c27343c5227634d2bc088961c52abb558ece7215beb89fed1e5207966f0ecc83a923082dab4db350afb32a790eed161c5490cb85ccb42afe1ee28e2a4ba538ce2ccf33ae1ce5e9a6a3945499c468ce761197162dac600d0e39454f8989cd62ec5fe08a88958d1604877915f15f5ea3865452204b289dd5b89289dd554460755b21a438a554c8)
    (by decide +kernel)

end CompactNopert231

end
