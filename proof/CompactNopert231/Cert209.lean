module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 209 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_0_218 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 0, 8192⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x1178e75ea59c6950bdab7514596c15c869a93305ed3ba9a472fb540b56afc9f3fb464d585550262f0f2fb67ab8a2bbf86f333bdac13bd64637363f313daaf51f19236c84c36ee4a27b12e96972343a04144d5abcd35a308d5995939a30b794ee0335e710656006d7c07cf063556057b4e204a9373c42f35786a01d570b9950bdc27404c761e62ec35e620da87e4bda990edf1dcd3a9d49eebc8a03ba8dc1827b9ac0da999ee72a576cd0ee685d2c2cf6bef66a05cd13aeab9ace387138aaecb6154d54ad8fcee69c820da1ae9b6c6f3a91ab5567de633667c1bc96755ae59c9292ef1ab93cf322b7955a3f63b9a40caa573ea6469d52d361636b9ebd5ddd9b364aa31bb9a71065689ed4b376fbaa0ed0aaa21f569acf8a904e69dd51ed580197f06944e69dd4c39f109a75534131d87832b7faaab4a8d7882fbfb64c2efb46269d5508)
    (by decide +kernel)

theorem part_2_0_219 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 20480, 16384, 24576, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x76c519c32cdabba367a1908b372a88f6528f40b8eae0ccb8dcedaed4ae2882fbc1f0deec5ddd54d1ee105f72dc9343c3758b38825fc54e11b51cd94a451971446d3f25725774bdccfd8734e4106dbcbd57371c8a80eb10694f68bca171c8e80eaf0b7cb3f293b8fa91cd38655df791438d93714ee691d2e23af5c459d370ae80c371c8e9d079ad91afbaad7af064a3976218ad37d11cd38e56f31962bc1be8b2b9a413bf1ccf9d04ae20950797a375fcb9d32f750998bc51ed04734e29509ae3c12396585a31da41ba546a1)
    (by decide +kernel)

theorem part_2_0_220 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨20480, 24576, 16384, 24576, 16384, 24576, 24576, 32768, 8192, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x3af60e2d18733510a496c06876d0a8b5afb8a5dcda5c5500082fc4d50bf1c78c3bd630337b9a518bd6e74256d8558b9a3e78cde7d5419b44eb1b4e4b8f54dc0a19b4ae821cda115a755ea66909166d3ba8af074c2c6b0f908a1d48f01c7a6d37cbf00ee7b4e51075547a4c1199f393a06c709f55723dc71caa34b352905ed5437f23962122020994f47d9bb45f97762b47bc0302f6a452acee21fa7ac7d8bd37463d7217b84f379560131787899219a57d42f12aa37789749d997bc34a37773c41755c5acb9afee5ce3eb53028b780cf734e40da7c30132f0b6a464b40a17b8e49453f2110f261f4410ee69032b4f2d66ac4cdb0ad79c2e9310d37713ae574baa17104e9cb69195ca6cb2b86ce7aac042b2a8b89ee69036b424c56564e1382872053b9a40ca915f1daa2031da455b16355dba1579840c171b339a720a56a589263b222e34b809d997b7734e414a8a0e166eb1bcd6815af105d14ae636be88793043bda40cacfce11da455a03fc586429817c06134e474a8d4)
    (by decide +kernel)

theorem part_2_0_221 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 16384, 24576, 24576, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_2_0_222 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 0 ⟨16384, 24576, 24576, 32768, 16384, 32768, 16384, 32768, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

end CompactNopert231

end
