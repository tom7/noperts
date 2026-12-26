module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 188 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_141 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1e7a25fb1aa663546d9aae144cc4a85d3c626bd77591e677925add927b32e9df35c0d9e0537b5280eaf7a38a6978d531b745330aad8bde505dc4c8b60309ed43ac3dcd6d413b90289ec43b1a77488dbee660a26a944f6b132aa9c73eaab85193785d69aba520bd2ab8c80e56ab77e31ad60eb3724a28a188ce799146272530c6c5e6952764139a945b6ce2c09cc12a426141656221252e0c48029ad22089b5816a60779c6dd14cc29405dab16f0518616a46ec6956eb20344cc4aeb945008fc760133a3222269285d26f4e8e659b94976c930a69715c9a819a46e87739b420cd257212e5191e7e1d8ea1b45520262aea1c4f6a032b89193e0bc911ae489d434ddb2d5de2306aac0a19bd8995bfefac1391ac7002f313322bed465f5d7499ab2f6a4620dacfd0bde90627b92ea26127a9c62936a36e16e59b44e95370e9717cbd94d0f2866e6965613100b2719be24fbada8296e0513dcd4ca13120b22a1cefa418669555a3560c334a914da5e3960e74c2d48dc99be898)
    (by decide +kernel)

theorem part_2_0_142 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261016)
    (by decide +kernel)

theorem part_2_0_143 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x8931d02171aa05e91ba1b757a1a71750a864a03a9c1d92a615637c2bb2ad03352333467a18735cde6a3a4ebdd57a5030c43ea7189e25ce1bdcd33785d093bfadab02e597055b09654a250ca714f305f06a9442ec6ed914c02f4b479546d30e80bd456c667cc506861273e909205ed53ae515518d0617b14eb3b1e4f411a30ab7b3a4e79f5047b141667c8cd341093e1374102f6a9d8e67082f52adc48692ead24817b50ed68ead1c5e411ec405d684)
    (by decide +kernel)

theorem part_2_0_144 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 24576, 32768, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b8d1dae042d3b2e6923b66913a7053744e692aa9e25abf2c40b44a979e91bc8a30bda975e26db0c336aa9aebca0634ba9053695d5294c14eb880aeac8071885d76cce414b133d60cd8d1c829b4aeb515ef324cc2a9a5af36d74b5709a066d48e5867bd92665463aecd376b55ba2f85a9d151b5250cb130aee4d59a999332ab02f27a8413ccf2b688b36a4a29625c65bbe05c9d938c648473e4ed2c8b8a6d6103697f34f373b97367e10b940131b97004430ebef219b5892dafc2562ed6d10834902eb84f4f138d0659c92d4c1f0b16b398a4b2b6a49b4aeed0ead56e93126d285a84b9d6cbf82f0534a89c2a28da928a571070eedd3314182f6aad6f8ad60ead38557288bb6b336b8e175a5672f836cceae2f895a756543a4f44dacf46ec8c29da518656b052735228c2d38ddec85e5aae2a3cd42d38dd0dde4af126bc2ab84c17458bb3c6a1734eea94a31ea1b011a00979b478a42f735d6dc7c0e09a058aae55c5acea43163b9a4186d385a7366ac35218da14e42e695295e92819dcb51bda175c3244)
    (by decide +kernel)

theorem part_2_0_145 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_146 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 16384, 24576⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3410cae1acb1953245eb2865739e7eee838bd6574bdafca15ddb5233595d85be4ce0c61eea254a4e5dcf8ccb8b4a1941e396731ce2d595d69a65a37a162f563e82830d451b7504e543c5662ba50)
    (by decide +kernel)

end CompactNopert231

end
