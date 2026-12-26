module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 161 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_37 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 8192, 16384, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xc59aae6172d53ceb96dd96ed6d56d205df10766bf34bd7d5ab391dfc42be291c722a9c951a576419a6215cb0baae0c334c615bb501e4980cb834c19422755ccd05aa8c7d56b105ed571a9d20c2f72ab46a164a1dc554b715ba5c102e5ac0a7dfccb3629ef6852a33e581fbdc068bdcb39ad91b38c4e32ecfd205ab565e981aee0c2f709db031db5399dcd9997a69d4e9f0051ea2df0e59c820da7fd62bd147082aa02f5cd7e39e0a6cb2fc5b69f746f052b47400bedf9304b9ab39041d4b696300ebbb6d9b1364fcf402b71b539dcd59436cd29918e233b332e669c8e59ca40daa68a3145d6b76449f8eab9e62865ea79c4c94f60d0d6af7b551ca0339e73103684dc8)
    (by decide +kernel)

theorem part_2_0_38 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 0, 8192, 0, 16384, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe1ec0bf41aafc8fd9d1305d6a12a3716e833304345cd0ca5e94478167f4b4b58b0719d2e58e2b643195c10d17add99c3bff82b048a2c5660ba13060b25bc4217b9565d536c9d7e381ab205740c50caf96832d9e55b02e1c300635e201068b9a595bdaa14ac522b32b1a9b4b3540b8ca89504fdee9c5171285d69cb80552e74658bd53631400847861fbe88804164f4bb199c4b17aae7f7ab9cb7748ad25756634d6bca995d58bd2575ca8e20f92f5ec6a529d305ee2b43b359aab628d40ccaab2ea96e93bd32eaf8a42e84c202ca3728e11daa1f0cb16add38310069d1c5ee8ed3794164f4bb2b02ce2aaae1d9cebaae255545eb7615ab076a7f935ad5a1e2f5a4b2a8d061fb2c47c4a94711957f6c9792aaa07668164f514314391989cd2d4db4cb7d360256b6627241ddd65a01df28a9250eaa365b29eaa98bd56130a0b27108935038a4fad8ca922e33ae5e2ce28cd38aac62b19ccb15ab004a0a21a14d15a406673944ad03a5ca23b5a9a2e6bb2550ab808ac434e2d7590ed2faf129a2e55097564b8955894ffd64a4884f2fb00e69c5aebace677dd6c9a2b3262ea7394e039b396cb61466b49656b6d25d39672466b4baa96ee5c779048cd69744b59836fa858ad2aa3733a1a67156273876ed376f7148ad25749380b56a40870e032e292bb36a8631048ad2a991cfe98919a55884613080b2)
    (by decide +kernel)

theorem part_2_0_39 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨24576, 32768, 8192, 16384, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x261c16)
    (by decide +kernel)

end CompactNopert231

end
