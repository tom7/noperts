module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 155 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_16 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7098cc3ceee7746b89bcf6c12725955714dcb37f82fdb64c8945eea5e94c12725a156db3594e616842ca26758c0953d4e1c1e2832ad9968df07ade8b944aebb33c63d0aae515532c2d02bb59adb6c634a2b762f6c71db373d172419d665a67edc76a2e5143af372e949328add69a8e1c125c399edc2da938197feb8263f0f2e9bea176abd21130dfec6c9b6b1be19a6d563ecc2469c555dd262724075b3ad69d84b5d78c90734ae1bd3dd3fa29c6672bb1170e23bd1ce7121394524b48dd2c7fc1c33f2078fda7fed8b2ac4e1ac4c56375970eddafa6ee2c80da8e4d4bfeed9c37638ec78b42b6a79452e96daff528989d54b55b724da51aac5ffb18ad33d68fa93572c78b525956a72d8d313aa1ef96d76c6989c4eaa8135d178d86eb160c52275b77d912c5aab5dd7d374331339680c73c64bcccc3bee6343aa4c9bb65a64d39876bbd2526c0f4a740a29452e968c6e14705c468b8)
    (by decide +kernel)

theorem part_2_0_17 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_0_18 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

theorem part_2_0_19 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 0, 8192, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x16fb76c338e9626d338f0e79f3ce13158c32abeddaa0e4d107151dd6eabc69536ee44c46076468cc68e326ddaa6ea862b4bb38f5a2fd0c7da28a88d5460454378464e5d9c7b31c54a9098b0592baacae08b8a9595d3a34bd40cf9a26235557db5f563767353ca2975a17a25adb6dc51b418ed9ba9cf19328a860b42638164d96b5b7bac4ca1cd739795ad6a51525f0ca7ecbcfe8c638a971bbe8db585d8d311ae294689c8)
    (by decide +kernel)

theorem part_2_0_20 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 0, 8192, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xc84c3b027f64c501a2f595d742717721766f28881ee7f2c0635cfab6a58026515a4c5b5ec585a1431b7671b4a262ba1f68bf7dd02c8c557c85ef5c4918aa87b342b0efbb0492d25778886758492caab47bcd50dbb24542964b4be1ad9378d8cd87b034d157ac02914079c45eb4a255a6d4e9087fc4e1ef77dc2e2933a4d79847c9a1733c56738d9e57ca2b522d323c97cdcaa385c2776c4692fab844a2f5caca3c58af8b5f6b3832e514bb1155e2b56f52d9d5ea9382bec671c2e5141a514bb545096652734dfe33c984eddca3d911192d2735b08f7cd3344496a8a76a1bd5777dfb2a945cb2e514a2589855c87de432f1d3197c020124a1f1a65ed7261791e7e676df6e87bda32fb89292804a25e755bf74e4b525d6a39)
    (by decide +kernel)

end CompactNopert231

end
