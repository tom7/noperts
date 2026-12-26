module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 163 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 8192, 16384, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x320ec8d8afc1a97636389a91bac08f6e6268d551f6d6064d12a31bdc594da914a5cefe7b293aeb1660708b92aea86133934b2bcd9645935514d49f72446bb4c76a74c9a175ba3f989c9a954389faf35869cd04177e9da0305c57bb38484ce4e686d8e3cd43780a970552c04770e0ea3a2b77b164d4ba99b7e5f156f6988ed46368ea8ee68065b392432b91e8499c952ccbeeeeb456eb5e74bced0baca4b837eab725c967273536b911b67ef1b9a4b599bbdda1c34a6d49654d5ce109a9551e11c45e899955447b6c63b4906b255eaf91346dad7691a5b874ce4d28c5a8ae7b0a692aa857ab58f2f4e2dd972d282cdc9743829db3c2a643d8f3583348dd8da5962ef41b4aab046b54cc189c92bad39)
    (by decide +kernel)

theorem part_2_0_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 8192, 16384, 8192, 16384, 16384, 24576, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x14b7d1cc6d2aaa6da62e496b2d762ef8d8700e99b46294a1b30a3939ca5d4b6bb8a6d2ba96924dda0a69548282afd4820c999551e56e731b368912cd07da71d6d587a5e3e39b2cdcd4ca7a6c80154bad2ddbf1bc14be6a3699b8aecb6cd19cd2154b0d07977dd8a17f052cda97519ea7ba56b41133685d8d2d23516ed50ccb513369472baccb83bd67940b36a4aeb44c6259b55e9ed0a692aad3cf684d185557365c87930cda974db175fc2694617829b32baa846c6c04041a8b0e6b4fbf231bb665188369098b059247549cbb8344de177da080ede1cdbae034d030ba889ba6978a11c550cded74fe3f11b8b0bde1ba35c337b5d2583b0866f4ba65aceeb9cd21576a873cd47a42ac2d491f8274ff5550f689dc9cb8a192690aa11171a4c2f4aa537c695f6721948a57e2ab616ba8a680713dcd486d098c0593ef3ca9bb7c5a8a27b52eb7a0bbaa2369f8cdbbbb6572a8043da91065813160b22ac3351e4aec806615d00813d89760f4e69c)
    (by decide +kernel)

end CompactNopert231

end
