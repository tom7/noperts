module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 73 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_316 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22656, 16384, 16400, 16368, 16384, 16352, 16368⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xddc956a5751348ab02f21b6489877ab1d9efcf7be3f620d9035c6bc417631c158da812abdad3c3eaf0efd8f94fe105702b6f6882ef1598f52f353dd74e820eb54148d85e413b4a6db46379154041517f42ff65ff2404d804cf9b9fafc0bea0c52d1f6d5735e41065918e0ac6d4095859c07323cdc286e35502d1ab00cffaff6b15acb36c7b8cab3e0d297c33d36f6906194aa1f0dda5dafb4c31b9d5372f20c2eb09a954c8a34337b5b714df2f20c2e9118e0ac6d4095c047491cb6bb2f321793938fd417906e88dd66c66f20954f01cc8f360043ffc7ff2e9ae79ec7806eeeee599a929566aba4669e104a928a69cf690620db00cffaff6a59f7379a480b5f560a2eca20c6c07adb5596f690620db0093feeff8b20198e52d0c9b3d19ccd2778c760000d8edaad348ebda418836cf08547ac2d4d49ad739cc0de40bb3474bcd37f3ee179158c1ead541a6d3148d55d539cbc820bad61dbb6185814b64e5a950f20c2e809527ed0ba58a357cc00162068f6a178f2082e98033ff5ff6cf3c2a5064f3cd2623f37d6b252bec7b4820cac766f4ca46d3cceda5a133cbc830ba22fd72ac88f20954c8)
    (by decide +kernel)

theorem part_0_0_317 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22592, 16384, 16392, 16368, 16376, 16368, 16384⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x3a0cd20bc6ad2b8cf9898db682d0f4df7415a0bda27580d9aaf48ccdabc1f465e515e74a43762137ded105df6942330bc6ac03a7fc6ff4159678d9b7f8747dd8c345561fba3e6a1673da410659c564d1234d1f7e13e0898dbc72f617904e90399d494c2f1abc58bf2c768f7e67c380abb2b286f205d8b573364942d0132ca64d48cbc820ba44)
    (by decide +kernel)

theorem part_0_0_318 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨19968, 20032, 22528, 22592, 16384, 16392, 16376, 16384, 16368, 16376⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xf6c5f305a6e03991e6cdac6b600352b8ca083d8bfa3f1585ed13b1958c96da8cd6d77a4569d34282f689d803effc1ff2b0d3d2d9519118db9d356bcd5c6e68ce30e7b4820ca73d9683b8d3eeece655adde4fd05e41bb87cd163a0da45634cf51c25143bf6d4cb320d1ca79041758968ba809c1dcb306bb6f26d53c820bac8a536da31bc8aa0c684991e6eb625868da1608a00dfab1cafa1bc8176e812c4e4e2ae8549622f7dda505e413b3402d0ea6a6ef9d5c4a8e5091bc81743759b19bc825531136fcb047138fcb046ebaf7f0994f9445edd647b4419701cc8f35fbf3cfa6fb24ff476a97527353c820bbeac79d2b65990e8e9bb67a3d682f209d58b8fec5c6f75b259ba39fb1f284f205d2cff0b8c268f2380d2df13d4bc820bb17eb956447904aa63424c8f355de0b70fd902a63e6e990f2082eafd72ac88f20954c1)
    (by decide +kernel)

end CompactNopert231

end
