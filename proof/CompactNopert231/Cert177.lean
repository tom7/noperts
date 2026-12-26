module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 177 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_96 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 16384, 24576, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x64ce109a7574a962ef47182acceed09a712a64fd98c97ca2d28a2d5ba9b201de660cd1689d779578427e82306f4baba9807345cd0cad8f2f4e6fe8bbfc6d8ad460da03194dcfad60868ac4ea5edd299b5d37b8245ab30a506dce1162657d1ae8ce260aa313e8e6171956e08631ec50b94ad00a8d72086202e50b94aa7c6e14976fd82a32ada29e56f40a8cabd298afad1460aadc91d90806e7f8072c5ca8757609f4730bd46747ac322c5ea96a4164b08d10aa2aaa186f9fb1a2b55b91123be3c4d383ce2b049cccbbece4dc03c5ab31436b98a3e3782053d335475f1fb2ace49348e90687e453605c5ed5985683facc03d7c621a2f0baf2c4ef18f2f79caf23211cf4f17acc59446a7cf1bda13ad11ab285d5f6a87dd837c4c1757755aafa6b28f8942ea8d39)
    (by decide +kernel)

theorem part_2_0_97 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 16384, 24576, 8192, 12288, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1b20660cf16aaa0de67a6a701454101111100ee698a197cdce8f4af072c52c9029a2e2bbcb35513306e3102e865e478390d172be5748e5c1a7be1882a555d339006879ac012d8ace595cc23ae1250d2aa06cd5019b1798b2b9012e273d2d3f85f02b62f59655144a6addad12cfdd5cb7018d17b8b2b6e89a71554a1d4619374de52c5c67446530ad6c5874df4ca781dc6d90088bdc62caa2)
    (by decide +kernel)

theorem part_2_0_98 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 16384, 24576, 12288, 16384, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3396c26982ab70e5b9966c2b5822e2d28658ee76af4f19906d8acc1945ef5631a0c2d599d1b3aab95665bcf70caad4ba59009e4e600f2af5b622d598a20eb12fb02219a2e553066ef1062e33af744d2cfdf848bdc5761b8e3d1962654fb8bd6d291fbb06d7aa9d29349c57435c4c298faa02c17a2c9ca9a827dfbe82c593d570885abb15d442c5ee75deb27ce4f2aae616fd0c1b63c0728469f4bae816b4223d3f77d26de3d16517b8368092c34cbfb948e9c2feda143b71004965171a5782166c102a2aa6912deaefd1f26ed00e5938ce96a3b49964f5501646b27e341854555f9ea061c1a0dc2f52ac3eec11070285ea558aafe3d541bdc50ba5a9a3cff40bd4ab50bd8f8e808a78554c42f34b89b329a5afca08f938aec105a1fe7e46b7fcf53a401217b8ae870e489128d8bfc6a3587fd4a88445604eabbadb218bdab95a9cac01ed1a8c4cb05ed3ba15cd62b560c316add4a34c85715dbbf629b73dd2df007757a5f0d8acc50db12bdb3bed02be215429c1a7b60cd1715d678e4b214e332c80c18bccebcb8962f54c51a)
    (by decide +kernel)

end CompactNopert231

end
