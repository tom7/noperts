module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 13 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_0_0_46 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨14336, 15360, 16384, 24576, 15360, 16384, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0xc8f5d30b1066da826a43b246db9aa2a60560041f1a81f1d7220054ec4772618c255340c12a7011e15a7dd26cab1933181d30258337c8aa1815731d36c512237197980b48dd8287b985f4b78546c481d6708cf4765946902b00e7b3618fa7b7ce22ca72d5ee50362d2094b80871ca76e1ee160c19a90ec003cf75922d67e10c6a994eb4e71cca26a18257d6ea8cbae7348c0e9d5a7e091f50a90a819e4e968a0815eba08151bb05d10d2054c30001900cfd880016f8dc98afb374add79df5143288221ca9a020979e0c2a374b980c151b000ebb171001534ebaa28f19b5efd70590116a9a020974b77f021bf60a90ac224cde1d7bd7ed3485550026d72e88ae1e049044d4c7b19e3ef6c670cca26a18416bab5852bc4d986902b536c5b0b84bf72a1490bb346f50634815298a466ab2b294c5651a40a884489b8f88209c2226a1bab1ae3b039b350030301481bb00e125010053005bbce89a86ea6c81715f9ca91815ec54b04d00a1ab1cd3c5aee7bc8edb9c3b81cdb7b2d64b50b4694943a950c2094cdd2e086902a8ec8417ac3981430bb51dca596ceb0d40560addc9761c1e150314374962bc6b16beaa0815a39a155d7762256203a5c)
    (by decide +kernel)

theorem part_0_0_47 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨15360, 16384, 16384, 24576, 15360, 16384, 12288, 16384, 16384, 18432⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x103ea700a026a560052e2841b4d35fec6af0a9840ea83dfd3416304d2374c17bf71a86055e8de84350157e6661014356095fda2d15c1751b12074c1d35b2a8358e0a36280eb39370381b10e24a95efd7802921769df9b70e1991a5de2dc2a489d8f2f3b8fb0d02ea0815541dbec50e193750980a485d3d7b0cca2014255c)
    (by decide +kernel)

theorem part_0_0_48 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 14336, 16384, 12288, 16384, 18432, 20480⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x66569ea567581352b00799b94b485470ea8ae7abee09ad2394c015f5dbe852f680604e4974fb39f49bb18f2e0c023d51f692ca92d2305ad0aa65830eef130a092d2e8627883b76452bb84765434827049691cacf7cbb5fb3aa75c98891cf431943c111a601282d23b5f950b560d768172cc47aaacdc020705a412a2cedc310c5dd88990c0ee0c2d7c332a3d6a05a46ec1aed0c71608274b44ca0304b857a4b33e69a496980b48dd8d6f7b1d276708b90c0e8e5962057ca71c2069ea732e501825214f76188cf688da90725a412a805ff9b7b91076015fcd40e0903b0599a6cdaf46eaae0303a205cdb35cb3a171db0e0b4ba99)
    (by decide +kernel)

theorem part_0_0_49 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨12288, 16384, 16384, 24576, 12288, 16384, 8192, 16384, 20480, 24576⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x131b87807198218953202a1b8bc8f42a992d5483733543ddc4f28e514bafa5bd292d2ac471bc652d214032ba3c98b3bad4)
    (by decide +kernel)

theorem part_0_0_50 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 16384, 24576, 8192, 16384, 8192, 16384, 24576, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x4c661e)
    (by decide +kernel)

theorem part_0_0_51 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 0) (.c5 0) regions 0 ⟨8192, 16384, 24576, 32768, 0, 8192, 0, 16384, 16384, 32768⟩ :=
  covered_chart hV 0 (fuel := 76) (D :=
    0x130f87a779928a4eafdb46f0ef7c922b485d91e76fdf18106562b48dd31af3d23c52a936224988d532195fdacd5a06293ba623af91ac2ed2a16293ba34cecd5a26275620daf2468989d54204c3e1e6e6b8626357516a48b5693cab1dc3a0e19591cb19b159dd38d65e060969106741c3266c56734a1a36b6d4db99e2d4ba0b3668b1f40ed6aa9cad8ace695af9aff6b35a878b4ce8623)
    (by decide +kernel)

end CompactNopert231

end
