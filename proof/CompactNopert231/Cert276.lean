module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 276 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_3_81 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x202853aa7ac993202dac419b33883283ed543ea9ada72badbdcdcb3aa472d53ea29f26c16b469ca377ed1e54da72aaa3d81438033dcbe0052ed20fd77a7cac96ace50c5053f726ca18cd1187bfb077475b824ab186bce20cadc3b00f707bb3d36f9393700e1734e2953719b2db59c060df4034c9983b5c71065cb6796369c2aa25a151bb5d0140659c3b868fbe82d389d3dac758595234ea9c2dcaba9f569c4affc2bdf0e2b4e257da746a7469a1e569ca275af4ad1acbe46a5380cd3944e980b5d8c6b69d5ca9d3489887d769c4ac4d8ede689765654ed291d2319d77b36a269d5de525b9d2a277d5a7289d7137cddfa6455f1df76c1734ee0931bfe83646469caa9434b83e2e5d868d9942ed8d7c03a47314cbd033b4e513af2a7b2ac74d68d9942ecad56034ae8628918cd3946eb098505969d4d006b3e162d3ce1e21b3285dea60c91ed672ec246cca20cad5ea929a4aac6222abaa0ba9415a5189d395c0a8eaee4414da57584c482c84)
    (by decide +kernel)

theorem part_2_3_82 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 3 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x79d6af87dfb552e89a30a375110e2040084711217d058b49c76b3762b985ab55b9795e7b67bbb640338db325ab386299ead1fc2169d56a8e83cd540ad2ab9bf353be185ab4ba6dd9209b9ebcde8fe36564df5c2f6a872dd9173f6f6bd02f6a9db320d76902f6aadb7089d3200e92f09ac76a42e4b2d66667082d5a916d9a1d5c948f205e94a40fa6173200b0d978018056f4a7bdfb9063b9627590cded48edd2e0e7556e82066d4b5297d184c282cb561970c2f4a91a6d4aeb3d90334a910da73543dabd185ed4bbdd679066d54f5306b6cb95d0336b1dd7a63c30cdaaa61d7eba8a69285c8f6d184c482c84)
    (by decide +kernel)

end CompactNopert231

end
