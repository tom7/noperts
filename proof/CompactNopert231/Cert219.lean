module

public import CompactNopert231.Solid

@[expose] public section

/-!
# The certificate, file 219 of 288

Written by `search/compact/write-lean.cc`.
-/

namespace CompactNopert231

open Compact

set_option maxRecDepth 100000

theorem part_2_2_8 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨0, 16384, 16384, 32768, 16384, 32768, 0, 16384, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0xe13198797a719ccf14adc2c67098ec3c131d87ba5447dc7da59358a4e27dbef904c761e70aedb29c1abb3894c69452ff6a9c47b9c76d93546c8e67595127c76519e295dbdb331c3bbcdff9267dd1ad87b83e1d4897ee594cc58945a939afe00336ab39b1b4a35fe4f9b73318c6d4afd0d9c25c4777a4589315afc4da2c2694c48ad4bfd1f15ee74b166451328add91f370e28a4eaae8f9bcea3ed3a2d1ccf3fb96e0ac3c9e515a258512e02ec322364155d714aa65ce1162b5bf2e8ef6d5d9ebb945b6189a4b419d32af48d28aa8a97ce1dcb791623ee28d6d7a8d5a32824c5b41df6a8cd12ab214e1c468b87098cc3c131b8788f719efd29c858b8ef7bf19ddd9d145ac397709aa779a1cb92c9a97fbc979a06171a68fbdb4b58dd3268dff76332483d39c1962355bb56f8fbda0c59396f86324d6e318da555c7093d90bb1bddb91b2395ee5e3388e2aa2695d7a480f5694627bba8c131b879ee79b26946bf75f387ba5b73df742a2734aff7df26173799bb3139a57fc1b429c470e20475042b973df84863c5a57be5ab383be2a7deec6a162e3bae337b5269caac4e1cbba322b4ebb2b6da66c9a51aa92b7c0c713061b4aac2e2345c4)
    (by decide +kernel)

theorem part_2_2_9 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨0, 16384, 16384, 32768, 16384, 32768, 16384, 32768, 0, 32768⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x384c661e72d95af650b6d77c4aafefa70e28bcc57de2efe5a3d38bcaab850b875217b3ba86a466b2bdd9a77f17a29c56555c2711dd3ec568f6856898bcaff3518263f0f0657de977b350b17a9d70c52fbc7caaa8957f66cdaee346a7157e9330d8a832eb2d376c11e1fab60ba6ba1a442056978d29bda67751929262877ee6b338dc284b87098ec3cd24b78b8525e519c941cd1a5b6e89a33b575c89b444a0ae4722e5a8c5b47bb8ed6e3d9b1a73162e53ee867345c468b87098cc3ce67beb49215a75d968cbec06dba15ed55c5acebd9bb5e2ad7238e62865711170f75cd934e154ef6bdb49e2881734eeb64af6aa2e06e39dc4ae6eaba69439a7286549816f90f45b42ac2e1c388e131f8796bb9cea6bb1eee65faef18b17b4d3fa156dbad693898aa93bf6afa29ba262bfe8d923c8099f3dd2ee531a2e2bfd57ca3dbd1bd98bad0b1719fe76d1270131d87bb57530dc60aee3ca170ef16bd6f55ce3bec302d66cd8aca19fe1ce70ee131f879b9e58a7aad6f59de07801a2d59832a098fc3cce2c66aa4ad3057fab97c651e848982bf8368e1c264c2e2345c4)
    (by decide +kernel)

theorem part_2_2_10 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 0, 8192, 0, 16384, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x7)
    (by decide +kernel)

theorem part_2_2_11 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered (fun j => V j ∘ shift 2) (.c5 2) regions 2 ⟨16384, 24576, 8192, 16384, 0, 8192, 0, 16384, 0, 16384⟩ :=
  covered_chart hV 2 (fuel := 76) (D :=
    0x263016)
    (by decide +kernel)

end CompactNopert231

end
