module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 194 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_163 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 8192, 16384, 24576, 32768, 12288, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x156dc626e395538439dba732cdc675437322a3eec16dcb126e33b134bace1966e54ae39a5ac5de859b8cebe92e084000ba9440d48bbcf2f44c4638175bd4d04e3e2b2cc001b3839a62da3915ed82166d54a4563e16b58fb11c755d2080b9f86e3a97704d019cd39892a5c6ac673e8821dcd2bab45536b42c607a95cd3ba8b8c263da852b33dd8de27f30ae8044dcd31253ac42b937012c6bafd8f6634e0e6ca8a836163e383de2deba44bab83b67031652a362a3dae894fb7071b144069c5c62cad093878fdd1a83618d07b9d422a1b31d534e0a88d656e7675ae7792988f3818aebbb6c264e0bb6ca8403cda62bade89eae749c0ca9b93ac7f31b67033a63098b0592)
    (by decide +kernel)

theorem part_2_0_164 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 0, 16384, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_165 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 0, 8192, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

theorem part_2_0_166 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 16384, 24576, 8192, 16384, 16384, 24576, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x2cf664d38556f4b2b93501b3f52c17b4ed47d563e8ed6369c2947319a88fb9461c5225142d59dd7c9ae87e451358ac83bc0358f35b1d11be0d0a33bd8a10652f84a89bb2a640bda27537094b730b8e94c1f4314b56cf72c169d311e317a61d4468d7a1dcd63ad767a87972d40bd876c71b16b2ea01937bd6816ac4e95b2455bacb91ab385a8823394764d59d2946cd46cdc6b45a34e15600ed220b9b8c950b5627598a762b896bc6e766d5ab38832a834623ca6b4882bdcbd2c34e20bbb42b03f1d25ad71196d385d90b76364b6cd68285aa13abd6c782686abb360aac9d7e95f1027b5419535d99a2749b504f685d45b5e5aad84d3942e0b367a5b09a70a9026238bfce6d3854896346c828e0052d8775729ab5a80141e7e4007050bd5251dcd61056ae8ddc1b441522afaac4269902665e2a7974bde0877340e09df39f8ab60982102f69dd302624164d0)
    (by decide +kernel)

theorem part_2_0_167 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 28672, 16384, 24576, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7ddba491b44a34e51bad50cbaf4a659b4eea234ed76b387a166d33a7d69b60c76c474ed8d3695d8b2ca56669b5569c6aa64c6d2aba679133951b34a355a62a699e859b5561f9c86d4aac8c46d4a60499102de294d36a4a194cdf0cda55512eff59db927300295cfa979c655004b66918658cb3e1efa4ecb007a897172b4e375703b58da732a9e1fa52e0dc91752b4e3775af926946a974a499b6ce704694617506f199ba952eed8a8600f16fa1a45218040e6d408369920d5e72245d92077c031cb4803b1ca5aa3d09fb039b52810750dc0abd8eed2e6b3074cd998ae83cbb55b399a6d2ba8de14a8cd36ab026241645a4259b55826861166d55a813eab890ad3aadd1bb06d3895318c0f876b2f46946175b93db5846882ab910ad5f121a001fa815ddb1f6a72b830087b503106d7de8a24f7ada8144f6a1d45b5ced09a72a91971cbf84d3955b8e649eeb3705f80d27216730e514ae78d95ad1d5a412a13120b22d4)
    (by decide +kernel)

end CompactNopert231

end
