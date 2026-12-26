module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 75 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_323 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22528, 22544, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc9c5fac76741a099007799708b5b13c8176c03ccc68f523c43b7c315214d09e40bab06ecb5ac0bd2d9f3d4b2073154b2c7904177a48556ecc7f3352e6c36c66ad09e40ba74c3423a535ce515c9a5a4a923c41763398950e55aba7c37360cbf2f20c2eb51751d0a375939e3943387ba7282f20ddda87d9b4363b5b34d7b4d35f1437902ef4b0aaddd90665a5c8d5ca286a0bc827429f77342db48a6cec4d121e4105d9bc8eaf5a58e4a70ddd772e491e20bad0877f5bd8f0d9e40aac7ecca52dd1a6e5050c3612d91357c790417581afab1b9ae6769dea790f2082ec5b20aa999791a3b6acf33813c8175dcddfa779c9224a4698ee02f209d6a7dbab69ce796498d1bbb7a42146b2e2c6a70afa9cd9494f790620cbad25bd9a9789db82ad2a813c8175a07a0cd20bc6ab4f7989bc996708964b2ba4e5e4105d60eb6aa6d6b9a1a77b9ec3c820bae2)
    (by decide +kernel)

theorem part_0_0_324 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20000, 20016, 22544, 22560, 16384, 16388, 16380, 16384, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x31530cc32e9a7b4797832b22ad09e40bafa05c56e6a17915c9d8b4073bd60276897af7226974929f48f105d34adfb60a1154e961962dcfaa73b79061756df21b146d1baa186698b28953c820ba4330b1b545b4c1b9dd536dc0b11cc1b1e4105d5b7c86c51b46ea8619a62ca254f2082ee1e99f3a62da3bab0c39a516489591e20bbe42000da4846e2c996d5375139b647882e804d3b7d582444539d8658b73ee9d2de4185d078b129910965c5a496fd58e57d11e20bb128dfe5f45236e88afdb1d5f2f2082eb8b447414686b87dd3978a94189eb23c6177800519c0998b1ae8b52fdced536c2f209d6638d68b25f73aa99b7d8b9854f2082e9548fb56e9a5056b49ba5865a62a8ee3c820ba17febeab26edaf19f69f79277d3c820bb3be05579ac6b3a5356bd6e66cd09e40bad1877f5bd8f0d9e40aa81fcffb2cc8a6ac9666b3bb0c3420c79061753d6297468a5a14dc6bb6f26d53c830bb16e2152caa3bc0d236967ccd247882eb877f5bd8f0d9e40aabddbd68f2e048347013f87904177a40a9bb63f34a5d1c7294390bc82749abdeac1042a72618c5b3f53aa790617420acf8cb0892b1666cef0cd08a7906174b01af5586e35e67b4f79cf12f2082ec4c633cd37504f1db835cb813769e4105d64715929c88313de9480b7e562caed89e40bb15eeeeda275a42c18dce69a97904175a)
    (by decide +kernel)

theorem part_0_0_325 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16384, 16388, 16380, 16382, 16380, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x1ac1735e60970ae2c8d4b592e3d381c6bc41778f4519d7597f1ce8c522dc8d39ec2f209dbeb3a375d6f5ad99675de77f63eb0bc82740)
    (by decide +kernel)

theorem part_0_0_326 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨20016, 20032, 22528, 22544, 16384, 16386, 16382, 16384, 16380, 16382⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x20008001fff61eb489a87277791a33f02c918ec0ecdad2b88e6f6d7a483106d)
    (by decide +kernel)

end CompactNopert231

end
