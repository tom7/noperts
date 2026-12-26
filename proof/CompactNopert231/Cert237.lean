module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 237 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_75 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 0, 8192, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3b9f576abb7e37845cc03559674446673165770effa4303a6b68f59be68ccc51cb00273a3ab3615a39233315d67d6a14e22b65673758d089b4e576566b35db546dc5439a6a466e31657120db03c16e98b8a78b8aec0a7e5832c4cac5df0681695426e91fbad38db31a7171660013831b94cb1d4c37972466e31659f53947eb3e4cb0903534dc57842f8475949c32bdcacfdf44ed8d758738ee4744a374e2ae5df714b372ad7b5cac5f3726f5bbaa10f4aa80f173c62ce2e6987a972774b6fdd510a3718ae86b1ee1a78b302e7ac58b8ce8c5e33995c654347a9b3271caac0143f6955018ae32d2ca76ab6dc1b8c55a36f8672d64e3956926d107557b5c98a1b7d5af28dd2fe13b4aac9364e33fbd8f530c5da8d79461958824da105ed2bd337c84)
    (by decide +kernel)

theorem part_2_2_76 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 16384, 24576, 8192, 16384, 8192, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x65b591e295602e3bcf5ac2cd8a45a93bb287ccc330f724a78b5594539c783dabad784caa413b9cebd4500a0ce5ef0d9452735b33c668748fa226d337e6157300c7e1df4d425b9622d49ca3b4d1aca50691c858a46ec79193098b0593ad143d3c1964d3bb2177a45dc1b4e55584c582ca383dd5a1962955ac75dd1292c1f9d9fdd3268dd60143c622aa2264d0ba5d5e68ad9cdb2489d8131c0b251972834c86ab65b3864e3ee3cad9246e972d11a4d6a2882f5f00ca2c4237649339d207b59b1029d5889854df357ebb53269c62b4bdf6cd1b51c91ae2b27260190ed50b24ae3e7cf15fbc614fa7f53a323d7ebd1fb0d91ca395c28e82636d62c02df617840da72bad7bf321b4ab879f2098e0591fe593ba783694627a64f9d51fb1dc3bdcfa5b815d3394534649c2033a36abd06d2ab287cb5a721538759b10186d495d942acd7efa985aaf44b46276468d1e93560da51ab24d9cc5e385be90a234a313d3e27387f664269557ef1fb33a9993aacc59b9af8031ad9c578cb26af2971608cd0d5634b8a375c9dc556b91a51ae0b464e43993d4eb14139257c52e6465e2f6b51b8aab71078b79b5139ab8cf9ca3ab9bdcfc18dcd2be3ad9eabe659b4615c62ce4131c0b2304)
    (by decide +kernel)

theorem part_2_2_77 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 24576, 32768, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
