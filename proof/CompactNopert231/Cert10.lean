module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 10 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_26 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 0, 8192, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x98cc3c7fc65f85df843c5a97bd1b1be2c6adbc345dc5a105eaf73218f16a922b644547499e2d5ba7a0d7285f714ed5aa9431c969ee8350f168dd974f08f16aaa004a34e6f65c84)
    (by decide +kernel)

theorem part_0_0_27 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 10240, 16384, 24576, 8192, 16384, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x262f0f2ee7cd7a3398a537acc2a00f17d489d90489456839adee73a259a85e68b8b15ee3e4a5f1938d9a844ca2b74ae4991a6a134951d53c672d93250ddcc2ec82b02a9bd9a20496a9b35104e100b1aab48a87cd946a7265765750e05b56992c6e96c69b6808e7caac48724774573aa7475c989182d6557e244d325aac3574118acbac2a64b1ba4669aa4058d56edac408b22aa8925dd2764ca0b1ca5c8a7e50bd93931697534ce104b461168aa52414deab9412305b37ad10e0b54b87572147d9c444c98b75480a6bd807d64c06fa69b708379c16934b01a5181633c0883d8f382ddef3e501aed701160174befaf262ccef0b56517b510cb26b8246ec38da38f063924c59dd5196a774370cfa36a78ad2e83dd6399a295522f3e0cf14ab1a)
    (by decide +kernel)

theorem part_0_0_28 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨10240, 12288, 16384, 24576, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf48bd838ad2ac0503c5634b44dda3fc0389f3c98b49e58c7ac882439312775b)
    (by decide +kernel)

theorem part_0_0_29 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨10240, 12288, 16384, 24576, 12288, 16384, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x5eb6715c0a6e896515a1e6223157a861db51121262dee5be2af74cd0ef895af04e700e6f4f28ad2799c82b28b6d072d40bb8ab930ef32f1932b67094e4f5226505ba65cd9262b55164bd8bf744ff170dd0d8c025d19728c123b4fab564cf15aa587093235266c826a9d9f055ca0074e35c5ee4650df2de692d2075a6ad7b5552617554903742fbc27c92aa24ca93fdcc4e2768ca9206e86dab8845654c86ab0c523359154d86dea8499756738e0125a9d80016a5aa5ee6a774fd4e6a898fb78c586caa899ead54d2304af1e4981689b0e495540018e3407a80b9c38ecde061d3e8d8395936aa62a6918259b183e30246ab307d158691815698a466a0c52335ee086935b6b6a565ea8be5cfe944c2be9441a893e52a4918250db576f5c09a8d282491bade9792e40543363de9ae405484c52335431a6736668023d7c52275da64e33f9da57260c12d5c682ae8058d5da84c37e744172372b5a8b688dbb4ac60779a27d46dc30ac9a301691bacef08693540088119e7cd9085828d3c4946336bdc9d2e0918257202426a6aa610755239baa1bdd7048c12b3197233cd6302b1bfe8a6382d52d17718d9b4d32585d8161d596659a93c8c062c6eb44554e0200dcda591a71832007463549d9fb2257262461b4a2eccee89e25c9890caad19953d27c6c1cb54d45a699e0b48c52c31cc30d04b501b2320b38e54e4)
    (by decide +kernel)

theorem part_0_0_30 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 8192, 12288, 8192, 16384, 16384, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x29a4f00994f750ab39c264d5bdd8959497d2e92e290ba76ce1d8fd2840c98b75c)
    (by decide +kernel)

theorem part_0_0_31 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 12288, 14336, 8192, 16384, 16384, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x615b3e0279e737ba7a01ba5069c5c5d7262461b79533a4c2b4ab1cf12e60339b695782dc7062dd8ab8d7a7531c1ab74b)
    (by decide +kernel)

end CompactNopert231

end
